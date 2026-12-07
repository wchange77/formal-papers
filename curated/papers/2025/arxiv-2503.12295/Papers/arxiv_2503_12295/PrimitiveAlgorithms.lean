module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Liu, Jessica Grogan, Owen Dugan,
   Ashish Rao, Simran Arora, Atri Rudra, Christopher Ré, "Towards Learning High-Precision Least
   Squares Algorithms with Sequence Models", arXiv:2503.12295 (v1),
   https://arxiv.org/abs/2503.12295. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12295.PrimitiveLayers

/-!
# Gradient Descent and Newton-Schulz via Primitive Compositions and BaseConv

This module formalizes primitive compositions (`PrimProg`) and full `BaseConv` layer sequences
(`FullBCProg`) implementing least-squares gradient descent (`lsGDIterate`) and the Newton-Schulz
inverse-Gram iteration (`newtonSchulzStep`) from `arXiv:2503.12295v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2503.12295».gdPrimInput`, `Papers.«arxiv-2503.12295».gdPrimPrompt`,
  `Papers.«arxiv-2503.12295».gdPromptLiftLayer`,
  `Papers.«arxiv-2503.12295».gdKStepPrimProg`,
  `Papers.«arxiv-2503.12295».lsGDIterate_one_eq_primComp`,
  `Papers.«arxiv-2503.12295».lsGDIterate_k_eq_primComp`,
  `Papers.«arxiv-2503.12295».gdKStepFullBCProg`,
  `Papers.«arxiv-2503.12295».lsGDIterate_one_eq_fullBaseConv`,
  `Papers.«arxiv-2503.12295».lsGDIterate_k_eq_fullBaseConv`: primitive compositions of
  `(readSlicePrim, linearPrim, multiplyPrim)` and `FullBaseConvLayer` programs implementing
  1-step and `k`-step `lsGDIterate` (`app:primitives_gd`).
* `Papers.«arxiv-2503.12295».nsPrimInput`, `Papers.«arxiv-2503.12295».nsPrimPrompt`,
  `Papers.«arxiv-2503.12295».nsPromptLiftLayer`,
  `Papers.«arxiv-2503.12295».nsStepPrimProg`,
  `Papers.«arxiv-2503.12295».newtonSchulzStep_eq_primComp`,
  `Papers.«arxiv-2503.12295».nsStepFullBCProg`,
  `Papers.«arxiv-2503.12295».newtonSchulzStep_eq_fullBaseConv`: primitive composition of
  `(readSlicePrim, linearPrim, multiplyPrim)` and `FullBaseConvLayer` program implementing
  `newtonSchulzStep` (`app:primitives_newtons`).

## Source correspondence

* `appendix/primitives.tex` (`app:primitives_gd`, `app:primitives_newtons`, lines 103–211).

## Formalization notes

* In `appendix/primitives.tex` (`app:primitives_newtons`, lines 200–209), the display for `M_1`
  omits the left factor `M_0` from `M_0 (2 I - (Aᵀ A) M_0)` (`2 flatten(M_0) - flatten((Aᵀ A) M_0)`
  instead of `2 flatten(M_0) - flatten(M_0 (Aᵀ A) M_0)`). Both `newtonSchulzStep_eq_primComp` and
  `newtonSchulzStep_eq_fullBaseConv` compute the exact Newton-Schulz step `M_0 (2 I - (Aᵀ A) M_0)`.
-/

public section

namespace Papers.arxiv_2503_12295

open Matrix
open scoped Matrix

private theorem linearPrim_row_unit {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) (i : Fin N) (c : Fin dOut) (idx : Fin dIn)
    (hH : ∀ r : Fin dIn, H r c = if r = idx then 1 else 0) :
    linearPrim H u i c = u i idx := by
  rw [linearPrim_apply, Matrix.mul_apply, Finset.sum_eq_single idx]
  · simp [hH idx]
  · intro r _ hr; simp [hH r, hr]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-! ### 3. Gradient Descent via Primitive Composition (`app:primitives_gd`) -/

/-- Unaugmented `(N + 1) × (D + 1)` input prompt `[A | b; x₀ | 0]` (`app:primitives_gd`). -/
def gdPrimInput {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.1 < N then
      if hc : c.1 < D then A ⟨r.1, hr⟩ ⟨c.1, hc⟩ else b ⟨r.1, hr⟩
    else
      if hc : c.1 < D then x₀ ⟨c.1, hc⟩ else 0

@[simp, grind =] theorem gdPrimInput_apply {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x₀ : Fin D → ℝ) (r : Fin (N + 1)) (c : Fin (D + 1)) :
    gdPrimInput A b x₀ r c =
      if hr : r.1 < N then
        if hc : c.1 < D then A ⟨r.1, hr⟩ ⟨c.1, hc⟩ else b ⟨r.1, hr⟩
      else
        if hc : c.1 < D then x₀ ⟨c.1, hc⟩ else 0 := by rfl

/-- Constant-`1`-augmented `(N + 1) × (D + 2)` prompt `[A | b | 0; x₀ | 0 | 1]` used by
`PrimProg` compositions. -/
def gdPrimPrompt {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x₀ : Fin D → ℝ) : Matrix (Fin (N + 1)) (Fin (D + 2)) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.1 < D + 1 then gdPrimInput A b x₀ r ⟨c.1, hc⟩
    else if r.1 = N then 1 else 0

@[simp, grind =] theorem gdPrimPrompt_apply {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x₀ : Fin D → ℝ) (r : Fin (N + 1)) (c : Fin (D + 2)) :
    gdPrimPrompt A b x₀ r c =
      if hc : c.1 < D + 1 then gdPrimInput A b x₀ r ⟨c.1, hc⟩
      else if r.1 = N then 1 else 0 := by rfl

/-- Single-layer `FullBaseConvLayer` lifting `gdPrimInput` to `gdPrimPrompt`. -/
def gdPromptLiftLayer (N D : ℕ) : FullBaseConvLayer (N + 1) (D + 1) (D + 1) (D + 2) :=
  { wGate := 1, bGate := 0, wIn := 0, bIn := 0, h := 0, bConv := Matrix.of fun _ _ ↦ 1,
    wOut := Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0,
    bOut := Matrix.of fun r c ↦ if c.1 = D + 1 ∧ r.1 = N then 1 else 0 }

theorem gdPromptLiftLayer_evalCausal {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x₀ : Fin D → ℝ) :
    (gdPromptLiftLayer N D).evalCausal (gdPrimInput A b x₀) = gdPrimPrompt A b x₀ := by
  ext r c
  rw [FullBaseConvLayer.evalCausal_apply, gdPrimPrompt_apply]
  dsimp only [gdPromptLiftLayer]
  have h1 : Matrix.hadamard (gdPrimInput A b x₀ * (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) + 0)
      (acyclicConv (0 : Matrix (Fin (N + 1)) (Fin (D + 1)) ℝ)
        (gdPrimInput A b x₀ * (0 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) + 0) +
        Matrix.of fun _ _ ↦ (1 : ℝ)) =
      gdPrimInput A b x₀ := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [h1, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases hc : c.1 < D + 1
  · let r₀ : Fin (D + 1) := ⟨c.1, hc⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀, hc, show c.1 ≠ D + 1 by omega]
    · intro k _ hk; simp [show k.1 ≠ c.1 from fun h ↦ hk (Fin.ext h)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hc_eq : c.1 = D + 1 := by have := c.isLt; omega
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [show k.1 ≠ c.1 by omega]), zero_add,
      dite_eq_right hc, hc_eq]
    simp

private def gdPackReadH (N D : ℕ) :
    Matrix (Fin (D + 2)) (Fin (D + 2 + N * (D + 1))) ℝ :=
  Matrix.of fun r c ↦
    if c.1 < D + 2 then (if r.1 = c.1 then 1 else 0)
    else if (c.1 - (D + 2)) % (D + 1) = r.1 then 1 else 0

private def gdGatherRows {N D : ℕ} :
    (m : ℕ) → m ≤ N → PrimProg (N + 1) (D + 2 + N * (D + 1)) (D + 2 + N * (D + 1))
  | 0, _ => .nil _
  | m + 1, hm =>
      (gdGatherRows m (Nat.le_of_succ_le hm)).comp
        (.readSlice ⟨m, by omega⟩ ⟨N, Nat.lt_succ_self N⟩ (D + 2 + m * (D + 1)) (D + 1)
          (by
            have hle : (m + 1) * (D + 1) ≤ N * (D + 1) := Nat.mul_le_mul_right _ hm
            rw [Nat.add_one_mul] at hle; omega)
          (.nil _) rfl)

private def gdPackedState {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) (m : ℕ) (hm : m ≤ N) :
    Matrix (Fin (N + 1)) (Fin (D + 2 + N * (D + 1))) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.1 < D + 2 then gdPrimPrompt A b x r ⟨c.1, hc⟩
    else
      let off := c.1 - (D + 2)
      let blk := off / (D + 1)
      let pos := off % (D + 1)
      if hblk : r.1 = N ∧ blk < m then
        if hpos : pos < D then A ⟨blk, lt_of_lt_of_le hblk.2 hm⟩ ⟨pos, hpos⟩
        else b ⟨blk, lt_of_lt_of_le hblk.2 hm⟩
      else
        if hpos : pos < D then gdPrimInput A b x r ⟨pos, by omega⟩
        else gdPrimInput A b x r ⟨D, Nat.lt_succ_self D⟩

private theorem gdGatherRows_eval {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) (m : ℕ) (hm : m ≤ N) :
    (gdGatherRows m hm).eval (linearPrim (gdPackReadH N D) (gdPrimPrompt A b x)) =
      gdPackedState A b x m hm := by
  induction m with
  | zero =>
      ext r c; rw [gdGatherRows, PrimProg.eval_nil]
      simp only [linearPrim_apply, gdPackReadH, gdPackedState, Matrix.mul_apply, Matrix.of_apply]
      by_cases hc : c.1 < D + 2
      · rw [dite_eq_left hc, Finset.sum_eq_single ⟨c.1, hc⟩]
        · simp [hc]
        · intro k _ hk; simp [hc, show k.1 ≠ c.1 from fun h ↦ hk (Fin.ext h)]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [dite_eq_right hc]
        have hpos_lt : (c.1 - (D + 2)) % (D + 1) < D + 1 := Nat.mod_lt _ (by omega)
        let r₀ : Fin (D + 2) := ⟨(c.1 - (D + 2)) % (D + 1), by omega⟩
        rw [Finset.sum_eq_single r₀]
        · simp only [r₀, hc, ↓reduceIte, mul_one, gdPrimPrompt_apply, hpos_lt, ↓reduceDIte]
          by_cases hnot : r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < 0
          · exact absurd hnot.2 (Nat.not_lt_zero _)
          · rw [dite_eq_right hnot]
            by_cases hpos : (c.1 - (D + 2)) % (D + 1) < D
            · rw [dite_eq_left hpos]
            · rw [dite_eq_right hpos]
              have hpeq : (c.1 - (D + 2)) % (D + 1) = D := by omega
              congr 1; exact Fin.ext hpeq
        · intro k _ hk
          have hne : (c.1 - (D + 2)) % (D + 1) ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          simp [hc, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ m ih =>
      rw [gdGatherRows, PrimProg.eval_comp, ih (Nat.le_of_succ_le hm)]
      ext r c
      rw [PrimProg.eval_readSlice, PrimProg.eval_nil, readSlicePrim_apply,
        gdPackedState, gdPackedState]
      simp only [Matrix.of_apply]
      by_cases hc : c.1 < D + 2
      · have hnot : ¬ (D + 2 + m * (D + 1) ≤ c.1 ∧ c.1 < D + 2 + m * (D + 1) + (D + 1)) := by
          omega
        simp [hc, hnot]
      · simp only [hc, ↓reduceDIte]
        by_cases hhit : r = ⟨N, Nat.lt_succ_self N⟩ ∧
            D + 2 + m * (D + 1) ≤ c.1 ∧ c.1 < D + 2 + m * (D + 1) + (D + 1)
        · have hrN : r.1 = N := congrArg Fin.val hhit.1
          have hq : (c.1 - (D + 2)) / (D + 1) = m := by
            have hsub1 : m * (D + 1) ≤ c.1 - (D + 2) := by omega
            have hsub2 : c.1 - (D + 2) < (m + 1) * (D + 1) := by rw [Nat.add_one_mul]; omega
            rw [← Nat.le_div_iff_mul_le (by omega : 0 < D + 1)] at hsub1
            rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < D + 1)] at hsub2
            omega
          have hnot_m : ¬ (m = N ∧ (c.1 - (D + 2)) / (D + 1) < m) := by omega
          have hblk_rhs : r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m + 1 :=
            ⟨hrN, by rw [hq]; exact Nat.lt_succ_self m⟩
          rw [ite_eq_left hhit, dite_eq_right hnot_m, dite_eq_left hblk_rhs]
          by_cases hpos : (c.1 - (D + 2)) % (D + 1) < D
          · simp [hpos, hq, gdPrimInput_apply, show m < N by omega]
          · simp [hpos, hq, gdPrimInput_apply, show m < N by omega]
        · rw [ite_eq_right hhit]
          by_cases hrN : r.1 = N
          · have hneq_blk : (c.1 - (D + 2)) / (D + 1) ≠ m := by
              intro hdiv
              apply hhit
              refine ⟨Fin.ext hrN, ?_, ?_⟩
              · have h1 := Nat.div_mul_le_self (c.1 - (D + 2)) (D + 1)
                rw [hdiv] at h1; omega
              · have hdiv_lt : (c.1 - (D + 2)) / (D + 1) < m + 1 := by omega
                rw [Nat.div_lt_iff_lt_mul (by omega : 0 < D + 1), Nat.add_one_mul] at hdiv_lt
                omega
            have hiff : (c.1 - (D + 2)) / (D + 1) < m + 1 ↔ (c.1 - (D + 2)) / (D + 1) < m := by
              omega
            by_cases hlt : (c.1 - (D + 2)) / (D + 1) < m
            · have h1 : r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m := ⟨hrN, hlt⟩
              have h2 : r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m + 1 := ⟨hrN, hiff.mpr hlt⟩
              simp only [h1, h2]
            · have h1 : ¬ (r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m) := fun h ↦ hlt h.2
              have h2 : ¬ (r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m + 1) :=
                fun h ↦ hlt (hiff.mp h.2)
              simp only [h1, h2, ↓reduceDIte]
          · have h1 : ¬ (r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m) := fun h ↦ hrN h.1
            have h2 : ¬ (r.1 = N ∧ (c.1 - (D + 2)) / (D + 1) < m + 1) := fun h ↦ hrN h.1
            simp only [h1, h2, ↓reduceDIte]

private def IsGDPackedRow {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (x : Fin D → ℝ) (v : Fin (D + 2 + N * (D + 1)) → ℝ) : Prop :=
  (∀ c : Fin D, v ⟨c.1, by omega⟩ = x c) ∧
  v ⟨D, by omega⟩ = 0 ∧
  v ⟨D + 1, by omega⟩ = 1 ∧
  ∀ (blk : Fin N) (pos : Fin D),
    v ⟨D + 2 + blk.1 * (D + 1) + pos.1, by
      have : (blk.1 + 1) * (D + 1) ≤ N * (D + 1) := Nat.mul_le_mul_right _ blk.isLt
      rw [Nat.add_one_mul] at this; omega⟩ = A blk pos ∧
    v ⟨D + 2 + blk.1 * (D + 1) + D, by
      have : (blk.1 + 1) * (D + 1) ≤ N * (D + 1) := Nat.mul_le_mul_right _ blk.isLt
      rw [Nat.add_one_mul] at this; omega⟩ = b blk

private theorem isGDPackedRow_of_gdPackedState {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (x : Fin D → ℝ) :
    IsGDPackedRow A b x (gdPackedState A b x N le_rfl ⟨N, Nat.lt_succ_self N⟩) := by
  refine ⟨fun c ↦ ?_, ?_, ?_, fun blk pos ↦ ⟨?_, ?_⟩⟩
  · dsimp only [gdPackedState]
    rw [Matrix.of_apply, dite_eq_left (by have := c.isLt; dsimp only; omega), gdPrimPrompt_apply,
      dite_eq_left (by have := c.isLt; dsimp only; omega), gdPrimInput_apply,
      dite_eq_right (Nat.lt_irrefl N), dite_eq_left c.isLt]
  · dsimp only [gdPackedState]
    rw [Matrix.of_apply, dite_eq_left (by dsimp only; omega), gdPrimPrompt_apply,
      dite_eq_left (by dsimp only; omega), gdPrimInput_apply, dite_eq_right (Nat.lt_irrefl N),
      dite_eq_right (Nat.lt_irrefl D)]
  · dsimp only [gdPackedState]
    rw [Matrix.of_apply, dite_eq_left (by dsimp only; omega), gdPrimPrompt_apply,
      dite_eq_right (Nat.lt_irrefl (D + 1)), ite_eq_left rfl]
  · have hblk_lt : (blk.1 * (D + 1) + pos.1) / (D + 1) = blk.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos D),
        Nat.div_eq_of_lt (Nat.lt_succ_of_lt pos.isLt), add_zero]
    have hpos_eq : (blk.1 * (D + 1) + pos.1) % (D + 1) = pos.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt pos.isLt)]
    simp [gdPackedState, show ¬ D + 2 + blk.1 * (D + 1) + pos.1 < D + 2 by omega,
      show D + 2 + blk.1 * (D + 1) + pos.1 - (D + 2) = blk.1 * (D + 1) + pos.1 by omega,
      hblk_lt, hpos_eq, blk.isLt, pos.isLt]
  · have hblk_lt : (blk.1 * (D + 1) + D) / (D + 1) = blk.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos D),
        Nat.div_eq_of_lt (Nat.lt_succ_self D), add_zero]
    have hpos_eq : (blk.1 * (D + 1) + D) % (D + 1) = D := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self D)]
    simp [gdPackedState, show ¬ D + 2 + blk.1 * (D + 1) + D < D + 2 by omega,
      show D + 2 + blk.1 * (D + 1) + D - (D + 2) = blk.1 * (D + 1) + D by omega,
      hblk_lt, hpos_eq, blk.isLt]

private def gdIterDotPrepH (N D : ℕ) :
    let W := D + 2 + N * (D + 1)
    let W₂ := W + N * D
    Matrix (Fin W) (Fin (2 * W₂)) ℝ :=
  let W := D + 2 + N * (D + 1)
  let W₂ := W + N * D
  Matrix.of fun r c ↦
    if c.1 < W then (if r.1 = c.1 then 1 else 0)
    else if c.1 < W₂ then (if r.1 = (c.1 - W) % D then 1 else 0)
    else if c.1 < W₂ + W then (if r.1 = D + 1 then 1 else 0)
    else
      let off := c.1 - (W₂ + W)
      let blk := off / D
      let pos := off % D
      if r.1 = D + 2 + blk * (D + 1) + pos then 1 else 0

private def gdIterResidualH (N D : ℕ) :
    let W := D + 2 + N * (D + 1)
    let W₃ := W + N * D
    Matrix (Fin W₃) (Fin (2 * W₃)) ℝ :=
  let W := D + 2 + N * (D + 1)
  let W₃ := W + N * D
  Matrix.of fun r c ↦
    if c.1 < W then (if r.1 = c.1 then 1 else 0)
    else if c.1 < W₃ then
      let blk := (c.1 - W) / D
      (if W + blk * D ≤ r.1 ∧ r.1 < W + (blk + 1) * D then 1 else 0) -
        (if r.1 = D + 2 + blk * (D + 1) + D then 1 else 0)
    else if c.1 < W₃ + W then (if r.1 = D + 1 then 1 else 0)
    else
      let off := c.1 - (W₃ + W)
      let blk := off / D
      let pos := off % D
      if r.1 = D + 2 + blk * (D + 1) + pos then 1 else 0

private def gdIterUpdateH (N D : ℕ) (η : ℝ) :
    let W := D + 2 + N * (D + 1)
    let W₃ := W + N * D
    Matrix (Fin W₃) (Fin W) ℝ :=
  let W := D + 2 + N * (D + 1)
  Matrix.of fun r c ↦
    if c.1 < D then
      (if r.1 = c.1 then 1 else 0) +
        (if W ≤ r.1 ∧ (r.1 - W) % D = c.1 then -η else 0)
    else if r.1 = c.1 then 1 else 0

private theorem linearPrim_row_unit_val {N dIn dOut : ℕ} (H : Matrix (Fin dIn) (Fin dOut) ℝ)
    (u : Matrix (Fin N) (Fin dIn) ℝ) (i : Fin N) (c : Fin dOut) (idx : Fin dIn)
    (hH : ∀ r : Fin dIn, H r c = if r.1 = idx.1 then 1 else 0) :
    linearPrim H u i c = u i idx :=
  linearPrim_row_unit H u i c idx fun r ↦ by
    rw [hH r]; by_cases h : r = idx
    · subst h; simp
    · simp [h, show r.1 ≠ idx.1 from fun h1 ↦ h (Fin.ext h1)]

private theorem gdIterDotPrepH_lt {N D : ℕ} (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc : c.1 < D + 2 + N * (D + 1)) (r : Fin (D + 2 + N * (D + 1))) :
    gdIterDotPrepH N D r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [gdIterDotPrepH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem gdIterDotPrepH_mid {N D : ℕ} (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc1 : ¬ c.1 < D + 2 + N * (D + 1)) (hc2 : c.1 < D + 2 + N * (D + 1) + N * D)
    (r : Fin (D + 2 + N * (D + 1))) :
    gdIterDotPrepH N D r c = if r.1 = (c.1 - (D + 2 + N * (D + 1))) % D then 1 else 0 := by
  dsimp only [gdIterDotPrepH]; rw [Matrix.of_apply, ite_eq_right hc1, ite_eq_left hc2]

private theorem gdIterDotPrepH_one {N D : ℕ} (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc1 : ¬ c.1 < D + 2 + N * (D + 1) + N * D)
    (hc2 : c.1 < D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)))
    (r : Fin (D + 2 + N * (D + 1))) :
    gdIterDotPrepH N D r c = if r.1 = D + 1 then 1 else 0 := by
  dsimp only [gdIterDotPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right hc1, ite_eq_left hc2]

private theorem gdIterDotPrepH_hi {N D : ℕ} (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc : D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)) ≤ c.1)
    (r : Fin (D + 2 + N * (D + 1))) :
    gdIterDotPrepH N D r c =
      let off := c.1 - (D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)))
      if r.1 = D + 2 + (off / D) * (D + 1) + off % D then 1 else 0 := by
  dsimp only [gdIterDotPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gdIterResidualH_lt {N D : ℕ}
    (c : Fin (2 * (D + 2 + N * (D + 1) + N * D))) (hc : c.1 < D + 2 + N * (D + 1))
    (r : Fin (D + 2 + N * (D + 1) + N * D)) :
    gdIterResidualH N D r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [gdIterResidualH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem gdIterResidualH_one {N D : ℕ}
    (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc1 : ¬ c.1 < D + 2 + N * (D + 1) + N * D)
    (hc2 : c.1 < D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)))
    (r : Fin (D + 2 + N * (D + 1) + N * D)) :
    gdIterResidualH N D r c = if r.1 = D + 1 then 1 else 0 := by
  dsimp only [gdIterResidualH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right hc1, ite_eq_left hc2]

private theorem gdIterResidualH_hi {N D : ℕ}
    (c : Fin (2 * (D + 2 + N * (D + 1) + N * D)))
    (hc : D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)) ≤ c.1)
    (r : Fin (D + 2 + N * (D + 1) + N * D)) :
    gdIterResidualH N D r c =
      let off := c.1 - (D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1)))
      if r.1 = D + 2 + (off / D) * (D + 1) + off % D then 1 else 0 := by
  dsimp only [gdIterResidualH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private def gdStepOnPacked (N D : ℕ) (η : ℝ) :
    PrimProg (N + 1) (D + 2 + N * (D + 1)) (D + 2 + N * (D + 1)) :=
  let W := D + 2 + N * (D + 1)
  let W₂ := W + N * D
  .linear (gdIterDotPrepH N D)
    (.mul 0 W₂ W₂ (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul])
      (.linear (gdIterResidualH N D)
        (.mul 0 W₂ W₂ (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul])
          (.linear (gdIterUpdateH N D η) (.nil _)) rfl)) rfl)

private theorem gdStepOnPacked_row {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x : Fin D → ℝ) (u : Matrix (Fin (N + 1)) (Fin (D + 2 + N * (D + 1))) ℝ)
    (hu : IsGDPackedRow A b x (u ⟨N, Nat.lt_succ_self N⟩)) :
    IsGDPackedRow A b (lsGDIterate A b η 1 x)
      ((gdStepOnPacked N D η).eval u ⟨N, Nat.lt_succ_self N⟩) := by
  let W := D + 2 + N * (D + 1)
  let W₂ := W + N * D
  let rowN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  let u₁ := linearPrim (gdIterDotPrepH N D) u
  let u₂ := multiplyPrim 0 W₂ W₂
    (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul]) u₁
  let u₃ := linearPrim (gdIterResidualH N D) u₂
  let u₄ := multiplyPrim 0 W₂ W₂
    (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul]) u₃
  let u₅ := linearPrim (gdIterUpdateH N D η) u₄
  have hu₅ : (gdStepOnPacked N D η).eval u = u₅ := by
    dsimp only [gdStepOnPacked, u₅, u₄, u₃, u₂, u₁]
    rw [PrimProg.eval_linear, PrimProg.eval_mul, PrimProg.eval_linear, PrimProg.eval_mul,
      PrimProg.eval_linear, PrimProg.eval_nil]
  have hu₂ : ∀ c : Fin W₂, u₂ rowN c =
      if hc : c.1 < W then u rowN ⟨c.1, hc⟩
      else
        have hD : 0 < D := by
          by_contra h
          have hD0 : D = 0 := by omega
          have hlt : c.1 < W + N * D := c.isLt
          rw [hD0, mul_zero, add_zero] at hlt
          exact hc hlt
        let blk := (c.1 - W) / D
        let pos := (c.1 - W) % D
        have hblk : blk < N := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; have := c.isLt; dsimp only [W₂] at this; omega)
        x ⟨pos, Nat.mod_lt _ hD⟩ * A ⟨blk, hblk⟩ ⟨pos, Nat.mod_lt _ hD⟩ := by
    intro c
    dsimp only [u₂]
    rw [multiplyPrim_apply]
    simp only [Nat.zero_add]
    by_cases hc : c.1 < W
    · rw [dite_eq_left hc]
      have hL : u₁ rowN ⟨c.1, by dsimp only [W₂]; omega⟩ = u rowN ⟨c.1, hc⟩ :=
        linearPrim_row_unit_val _ u rowN _ ⟨c.1, hc⟩ (gdIterDotPrepH_lt _ hc)
      have hR : u₁ rowN ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ = 1 := by
        rw [← hu.2.2.1]
        exact linearPrim_row_unit_val _ u rowN _ ⟨D + 1, by omega⟩
          (gdIterDotPrepH_one _ (by dsimp only [W, W₂]; omega) (by dsimp only [W, W₂]; omega))
      rw [hL, hR, mul_one]
    · rw [dite_eq_right hc]
      have hD : 0 < D := by
        by_contra h
        have hD0 : D = 0 := by omega
        have hlt : c.1 < W + N * D := c.isLt
        rw [hD0, mul_zero, add_zero] at hlt
        exact hc hlt
      have hpos : (c.1 - W) % D < D := Nat.mod_lt _ hD
      have hblk : (c.1 - W) / D < N := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; have := c.isLt; dsimp only [W₂] at this; omega)
      have hL : u₁ rowN ⟨c.1, by dsimp only [W₂]; omega⟩ = x ⟨(c.1 - W) % D, hpos⟩ := by
        rw [← hu.1 ⟨(c.1 - W) % D, hpos⟩]
        exact linearPrim_row_unit_val _ u rowN _ ⟨(c.1 - W) % D, by omega⟩
          (gdIterDotPrepH_mid _ hc c.isLt)
      have hidx_lt : D + 2 + ((c.1 - W) / D) * (D + 1) + (c.1 - W) % D < W := by
        have hblk' : (c.1 - (D + 2 + N * (D + 1))) / D < N := hblk
        have hpos' : (c.1 - (D + 2 + N * (D + 1))) % D < D := hpos
        have : ((c.1 - (D + 2 + N * (D + 1))) / D + 1) * (D + 1) ≤ N * (D + 1) :=
          Nat.mul_le_mul_right _ hblk'
        rw [Nat.add_one_mul] at this; dsimp only [W]; omega
      have hR : u₁ rowN ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ =
          A ⟨(c.1 - W) / D, hblk⟩ ⟨(c.1 - W) % D, hpos⟩ := by
        rw [← (hu.2.2.2 ⟨(c.1 - W) / D, hblk⟩ ⟨(c.1 - W) % D, hpos⟩).1]
        refine linearPrim_row_unit_val _ u rowN _
          ⟨D + 2 + ((c.1 - W) / D) * (D + 1) + (c.1 - W) % D, hidx_lt⟩ fun r ↦ ?_
        rw [gdIterDotPrepH_hi _ (by dsimp only [W, W₂]; omega)]
        dsimp only
        rw [show W₂ + c.1 - (D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1))) = c.1 - W by
          dsimp only [W, W₂]; omega]
      rw [hL, hR]
  have hu₄ : ∀ c : Fin W₂, u₄ rowN c =
      if hc : c.1 < W then u rowN ⟨c.1, hc⟩
      else
        have hD : 0 < D := by
          by_contra h
          have hD0 : D = 0 := by omega
          have hlt : c.1 < W + N * D := c.isLt
          rw [hD0, mul_zero, add_zero] at hlt
          exact hc hlt
        let blk := (c.1 - W) / D
        let pos := (c.1 - W) % D
        have hblk : blk < N := Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; have := c.isLt; dsimp only [W₂] at this; omega)
        (dotProduct x (A ⟨blk, hblk⟩) - b ⟨blk, hblk⟩) * A ⟨blk, hblk⟩ ⟨pos, Nat.mod_lt _ hD⟩ := by
    intro c
    dsimp only [u₄]
    rw [multiplyPrim_apply]
    simp only [Nat.zero_add]
    by_cases hc : c.1 < W
    · rw [dite_eq_left hc]
      have hL : u₃ rowN ⟨c.1, by dsimp only [W₂]; omega⟩ = u rowN ⟨c.1, hc⟩ := by
        have h1 := linearPrim_row_unit_val (gdIterResidualH N D) u₂ rowN
          ⟨c.1, by dsimp only [W₂]; omega⟩ ⟨c.1, by dsimp only [W₂]; omega⟩
          (gdIterResidualH_lt _ hc)
        dsimp only [u₃]; rw [h1, hu₂ ⟨c.1, by dsimp only [W₂]; omega⟩, dite_eq_left hc]
      have hR : u₃ rowN ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ = 1 := by
        have h1 := linearPrim_row_unit_val (gdIterResidualH N D) u₂ rowN
          ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ ⟨D + 1, by omega⟩
          (gdIterResidualH_one _ (by dsimp only [W, W₂]; omega) (by dsimp only [W, W₂]; omega))
        dsimp only [u₃]
        rw [h1, hu₂ ⟨D + 1, by dsimp only [W, W₂]; omega⟩, dite_eq_left (by dsimp only [W]; omega),
          hu.2.2.1]
      rw [hL, hR, mul_one]
    · rw [dite_eq_right hc]
      have hD : 0 < D := by
        by_contra h
        have hD0 : D = 0 := by omega
        have hlt : c.1 < W + N * D := c.isLt
        rw [hD0, mul_zero, add_zero] at hlt
        exact hc hlt
      have hpos : (c.1 - W) % D < D := Nat.mod_lt _ hD
      have hblk : (c.1 - W) / D < N := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; have := c.isLt; dsimp only [W₂] at this; omega)
      have hb_lt : D + 2 + ((c.1 - W) / D) * (D + 1) + D < W := by
        have hblk' : (c.1 - (D + 2 + N * (D + 1))) / D < N := hblk
        have : ((c.1 - (D + 2 + N * (D + 1))) / D + 1) * (D + 1) ≤ N * (D + 1) :=
          Nat.mul_le_mul_right _ hblk'
        rw [Nat.add_one_mul] at this; dsimp only [W]; omega
      have hpos_lt_W : D + 2 + ((c.1 - W) / D) * (D + 1) + (c.1 - W) % D < W := by
        have hblk' : (c.1 - (D + 2 + N * (D + 1))) / D < N := hblk
        have hpos' : (c.1 - (D + 2 + N * (D + 1))) % D < D := hpos
        have : ((c.1 - (D + 2 + N * (D + 1))) / D + 1) * (D + 1) ≤ N * (D + 1) :=
          Nat.mul_le_mul_right _ hblk'
        rw [Nat.add_one_mul] at this; dsimp only [W]; omega
      have hR : u₃ rowN ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ =
          A ⟨(c.1 - W) / D, hblk⟩ ⟨(c.1 - W) % D, hpos⟩ := by
        have h1 : u₃ rowN ⟨W₂ + c.1, by dsimp only [W₂]; omega⟩ =
            u₂ rowN ⟨D + 2 + ((c.1 - W) / D) * (D + 1) + (c.1 - W) % D,
              by dsimp only [W, W₂] at *; omega⟩ := by
          refine linearPrim_row_unit_val (gdIterResidualH N D) u₂ rowN _ _ fun r ↦ ?_
          rw [gdIterResidualH_hi _ (by dsimp only [W, W₂]; omega)]
          dsimp only
          rw [show W₂ + c.1 - (D + 2 + N * (D + 1) + N * D + (D + 2 + N * (D + 1))) = c.1 - W by
            dsimp only [W, W₂]; omega]
        rw [h1, hu₂ ⟨D + 2 + ((c.1 - W) / D) * (D + 1) + (c.1 - W) % D,
            by dsimp only [W, W₂] at *; omega⟩, dite_eq_left hpos_lt_W]
        exact (hu.2.2.2 ⟨(c.1 - W) / D, hblk⟩ ⟨(c.1 - W) % D, hpos⟩).1
      have hL : u₃ rowN ⟨c.1, by dsimp only [W₂]; omega⟩ =
          dotProduct x (A ⟨(c.1 - W) / D, hblk⟩) - b ⟨(c.1 - W) / D, hblk⟩ := by
        dsimp only [u₃]; rw [linearPrim_apply, Matrix.mul_apply]
        have hsplit : ∀ r : Fin W₂,
            u₂ rowN r * gdIterResidualH N D r ⟨c.1, by dsimp only [W₂]; omega⟩ =
              u₂ rowN r * (if W + ((c.1 - W) / D) * D ≤ r.1 ∧
                  r.1 < W + ((c.1 - W) / D + 1) * D then 1 else 0) -
                u₂ rowN r * (if r.1 = D + 2 + ((c.1 - W) / D) * (D + 1) + D then 1 else 0) := by
          intro r; dsimp only [gdIterResidualH]; rw [Matrix.of_apply]
          have h1 : ¬ c.1 < D + 2 + N * (D + 1) := hc
          have h2 : c.1 < D + 2 + N * (D + 1) + N * D := c.isLt
          rw [ite_eq_right h1, ite_eq_left h2]; dsimp only [W]; ring
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have hsub_b : (∑ r : Fin W₂, u₂ rowN r *
            if r.1 = D + 2 + ((c.1 - W) / D) * (D + 1) + D then (1 : ℝ) else 0) =
            b ⟨(c.1 - W) / D, hblk⟩ := by
          rw [Finset.sum_eq_single ⟨D + 2 + ((c.1 - W) / D) * (D + 1) + D,
              by dsimp only [W, W₂] at *; omega⟩]
          · simp only [↓reduceIte, mul_one, hu₂, dite_eq_left hb_lt]
            exact (hu.2.2.2 ⟨(c.1 - W) / D, hblk⟩ ⟨0, hD⟩).2
          · intro r _ hr
            have hne : r.1 ≠ D + 2 + ((c.1 - W) / D) * (D + 1) + D := fun h ↦ hr (Fin.ext h)
            simp [hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hsum_dot : (∑ r : Fin W₂, u₂ rowN r *
            if W + ((c.1 - W) / D) * D ≤ r.1 ∧ r.1 < W + ((c.1 - W) / D + 1) * D
              then (1 : ℝ) else 0) =
            ∑ pos : Fin D, x pos * A ⟨(c.1 - W) / D, hblk⟩ pos := by
          rw [← Finset.sum_filter_of_ne (p := fun r : Fin W₂ ↦
            W + ((c.1 - W) / D) * D ≤ r.1 ∧ r.1 < W + ((c.1 - W) / D + 1) * D)
            fun r _ h ↦ by_contra fun hn ↦ h (by simp [hn])]
          refine Finset.sum_bij (fun (r : Fin W₂) (hr : r ∈ Finset.univ.filter _) ↦
              ⟨r.1 - (W + ((c.1 - W) / D) * D), by
                have h' := (Finset.mem_filter.mp hr).2
                rw [Nat.add_one_mul] at h'; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun r₁ hr₁ r₂ hr₂ heq ↦ by
              have h₁ := (Finset.mem_filter.mp hr₁).2.1
              have h₂ := (Finset.mem_filter.mp hr₂).2.1
              have hval := congrArg Fin.val heq
              dsimp at hval; exact Fin.ext (by omega))
            (fun pos _ ↦ by
              have hlt : W + ((c.1 - W) / D) * D + pos.1 < W₂ := by
                have : ((c.1 - W) / D + 1) * D ≤ N * D := Nat.mul_le_mul_right _ hblk
                rw [Nat.add_one_mul] at this; have := pos.isLt; dsimp only [W₂]; omega
              refine ⟨⟨W + ((c.1 - W) / D) * D + pos.1, hlt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
                  by dsimp only; rw [Nat.add_one_mul]; have := pos.isLt; omega⟩,
                Fin.ext (by dsimp; omega)⟩)
            (fun r hr ↦ by
              have hr' := (Finset.mem_filter.mp hr).2
              have hcond : W + ((c.1 - W) / D) * D ≤ r.1 ∧
                  r.1 < W + ((c.1 - W) / D + 1) * D := hr'
              rw [Nat.add_one_mul] at hr'
              have hnot_W : ¬ r.1 < W := by omega
              rw [ite_eq_left hcond, mul_one, hu₂ r, dite_eq_right hnot_W]
              have hsub_eq : r.1 - W = ((c.1 - W) / D) * D +
                  (r.1 - (W + ((c.1 - W) / D) * D)) := by omega
              have hdiv_r : (r.1 - W) / D = (c.1 - W) / D := by
                rw [hsub_eq]; conv_lhs => arg 1; arg 1; rw [Nat.mul_comm]
                rw [Nat.mul_add_div hD,
                  Nat.div_eq_of_lt (by omega : r.1 - (W + ((c.1 - W) / D) * D) < D), add_zero]
              have hmod_r : (r.1 - W) % D = r.1 - (W + ((c.1 - W) / D) * D) := by
                rw [hsub_eq]; conv_lhs => arg 1; arg 1; rw [Nat.mul_comm]
                rw [Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (by omega : r.1 - (W + ((c.1 - W) / D) * D) < D)]
              dsimp only
              refine congrArg₂ (· * ·) (congrArg x (Fin.ext hmod_r)) ?_
              exact congrArg₂ (fun i j ↦ A i j) (Fin.ext hdiv_r) (Fin.ext hmod_r))
        rw [hsum_dot, hsub_b]; rfl
      rw [hL, hR]
  rw [hu₅]
  have hkeep : ∀ c : Fin W, D ≤ c.1 → u₅ rowN c = u rowN c := fun c hc ↦ by
    have h1 := linearPrim_row_unit_val (gdIterUpdateH N D η) u₄ rowN c
      ⟨c.1, by have := c.isLt; omega⟩ fun r ↦ by
        dsimp only [gdIterUpdateH]; rw [Matrix.of_apply, ite_eq_right (by omega)]
    dsimp only [u₅]
    rw [h1, hu₄ ⟨c.1, by have := c.isLt; dsimp only [W₂]; omega⟩, dite_eq_left c.isLt]
  refine ⟨fun c ↦ ?_, (hkeep ⟨D, by dsimp only [W]; omega⟩ le_rfl).trans hu.2.1,
    (hkeep ⟨D + 1, by dsimp only [W]; omega⟩ (by dsimp; omega)).trans hu.2.2.1,
    fun blk pos ↦
      ⟨(hkeep _ (by dsimp; omega)).trans (hu.2.2.2 blk pos).1,
       (hkeep _ (by dsimp; omega)).trans (hu.2.2.2 blk pos).2⟩⟩
  · dsimp only [u₅]
    rw [linearPrim_apply, Matrix.mul_apply, lsGDIterate_succ, lsGDIterate_zero, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, lsGrad_eq_sum_rows, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hD : 0 < D := Nat.zero_lt_of_lt c.isLt
    have hsplit : ∀ r : Fin W₂,
        u₄ rowN r * gdIterUpdateH N D η r ⟨c.1, by have := c.isLt; omega⟩ =
          u₄ rowN r * (if r.1 = c.1 then 1 else 0) +
            (-η) * (u₄ rowN r * if W ≤ r.1 ∧ (r.1 - W) % D = c.1 then 1 else 0) := by
      intro r; dsimp only [gdIterUpdateH]; rw [Matrix.of_apply, ite_eq_left c.isLt]; dsimp only [W]
      split_ifs <;> ring
    have hsum_eq :
        (∑ r : Fin W₂, u₄ rowN r * gdIterUpdateH N D η r ⟨c.1, by have := c.isLt; omega⟩) =
          ∑ r : Fin W₂,
            (u₄ rowN r * (if r.1 = c.1 then 1 else 0) +
              (-η) * (u₄ rowN r * if W ≤ r.1 ∧ (r.1 - W) % D = c.1 then 1 else 0)) :=
      Finset.sum_congr rfl fun r _ ↦ hsplit r
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : (∑ r : Fin W₂, u₄ rowN r * if r.1 = c.1 then (1 : ℝ) else 0) = x c := by
      rw [Finset.sum_eq_single ⟨c.1, by have := c.isLt; dsimp only [W, W₂]; omega⟩]
      · simp only [↓reduceIte, mul_one]
        rw [hu₄, dite_eq_left (by have := c.isLt; dsimp only [W]; omega)]
        exact hu.1 c
      · intro r _ hr; simp [show r.1 ≠ c.1 from fun h ↦ hr (Fin.ext h)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hgrad :
        (∑ r : Fin W₂, u₄ rowN r * if W ≤ r.1 ∧ (r.1 - W) % D = c.1 then (1 : ℝ) else 0) =
          ∑ blk : Fin N, (dotProduct x (A blk) - b blk) * A blk c := by
      rw [← Finset.sum_filter_of_ne (p := fun r : Fin W₂ ↦ W ≤ r.1 ∧ (r.1 - W) % D = c.1)
        fun r _ h ↦ by_contra fun hn ↦ h (by simp [hn])]
      symm
      refine Finset.sum_bij (fun (blk : Fin N) _ ↦
          ⟨W + blk.1 * D + c.1, by
            have : (blk.1 + 1) * D ≤ N * D := Nat.mul_le_mul_right _ blk.isLt
            rw [Nat.add_one_mul] at this; have := c.isLt; dsimp only [W₂]; omega⟩)
        (fun blk _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.le_add_right_of_le (Nat.le_add_right _ _), by
            dsimp; rw [show W + blk.1 * D + c.1 - W = c.1 + blk.1 * D by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]⟩)
        (fun blk₁ _ blk₂ _ heq ↦ by
          have hval := congrArg Fin.val heq; dsimp at hval
          have : blk₁.1 * D = blk₂.1 * D := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hD this))
        (fun r hr ↦ by
          have hr' := (Finset.mem_filter.mp hr).2
          have hblk : (r.1 - W) / D < N := Nat.div_lt_of_lt_mul (by
            rw [Nat.mul_comm]; have := r.isLt; dsimp only [W₂] at this; omega)
          refine ⟨⟨(r.1 - W) / D, hblk⟩, Finset.mem_univ _, Fin.ext ?_⟩
          have hdiv := Nat.div_add_mod (r.1 - W) D
          dsimp; rw [hr'.2, Nat.mul_comm] at hdiv; omega)
        (fun blk _ ↦ by
          have hsub_w : W + blk.1 * D + c.1 - W = c.1 + D * blk.1 := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.mul_comm]
          have hblk' : (W + blk.1 * D + c.1 - W) / D = blk.1 := by
            rw [hsub_w, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt c.isLt, zero_add]
          have hpos' : (W + blk.1 * D + c.1 - W) % D = c.1 := by
            rw [hsub_w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
          have hcond : W ≤ W + blk.1 * D + c.1 ∧ (W + blk.1 * D + c.1 - W) % D = c.1 :=
            ⟨Nat.le_add_right_of_le (Nat.le_add_right _ _), hpos'⟩
          have hnot_W : ¬ W + blk.1 * D + c.1 < W := by omega
          rw [ite_eq_left hcond, mul_one, hu₄, dite_eq_right hnot_W]
          exact congrArg₂ (fun x₁ x₂ ↦ (dotProduct x (A x₁) - b x₁) * A x₁ x₂)
            (Fin.ext hblk'.symm) (Fin.ext hpos'.symm))
    rw [h0, hgrad]; ring

private def gdExtractH (N D : ℕ) : Matrix (Fin (D + 2 + N * (D + 1))) (Fin D) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0

/-- Complete primitive program implementing `k` iterations of least-squares gradient descent
(`lsGDIterate A b η k x₀`) on `gdPrimPrompt A b x₀` (`app:primitives_gd`). -/
def gdKStepPrimProg (N D : ℕ) (η : ℝ) (k : ℕ) : PrimProg (N + 1) (D + 2) D :=
  .linear (gdPackReadH N D)
    ((gdGatherRows N le_rfl).comp
      (((gdStepOnPacked N D η).iterate k).comp
        (.linear (gdExtractH N D) (.nil D))))

/-- `gdKStepPrimProg` computes `lsGDIterate A b η k x₀` in row `N` for any `k : ℕ`
(`app:primitives_gd`). -/
theorem lsGDIterate_k_eq_primComp {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) (c : Fin D) :
    (gdKStepPrimProg N D η k).eval (gdPrimPrompt A b x₀) ⟨N, Nat.lt_succ_self N⟩ c =
      lsGDIterate A b η k x₀ c := by
  have hIter : ∀ t : ℕ, ∀ u : Matrix (Fin (N + 1)) (Fin (D + 2 + N * (D + 1))) ℝ,
      IsGDPackedRow A b x₀ (u ⟨N, Nat.lt_succ_self N⟩) →
      IsGDPackedRow A b (lsGDIterate A b η t x₀)
        (((gdStepOnPacked N D η).iterate t).eval u ⟨N, Nat.lt_succ_self N⟩) := by
    intro t; induction t with
    | zero => intro u hu; simpa using hu
    | succ t ih =>
        intro u hu
        rw [PrimProg.eval_iterate, Function.iterate_succ_apply']
        rw [← PrimProg.eval_iterate]
        have hstep := gdStepOnPacked_row A b η (lsGDIterate A b η t x₀) _ (ih u hu)
        simpa [lsGDIterate_succ, lsGDIterate_def] using hstep
  dsimp only [gdKStepPrimProg]
  rw [PrimProg.eval_linear, PrimProg.eval_comp, gdGatherRows_eval, PrimProg.eval_comp,
    PrimProg.eval_linear, PrimProg.eval_nil]
  have hrow := hIter k _ (isGDPackedRow_of_gdPackedState A b x₀)
  refine (linearPrim_row_unit_val (gdExtractH N D) _ ⟨N, Nat.lt_succ_self N⟩ c
    ⟨c.1, by have := c.isLt; omega⟩ fun r ↦ ?_).trans (hrow.1 c)
  dsimp only [gdExtractH]; rw [Matrix.of_apply]

/-- One-step primitive composition realizing `lsGDIterate A b η 1 x₀` (`app:primitives_gd`). -/
theorem lsGDIterate_one_eq_primComp {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x₀ : Fin D → ℝ) (c : Fin D) :
    (gdKStepPrimProg N D η 1).eval (gdPrimPrompt A b x₀) ⟨N, Nat.lt_succ_self N⟩ c =
      lsGDIterate A b η 1 x₀ c :=
  lsGDIterate_k_eq_primComp A b η 1 x₀ c

/-- Compiled `FullBaseConvLayer` sequence implementing `k`-step `lsGDIterate` directly from the
unaugmented input `gdPrimInput A b x₀` (`app:primitives_gd`). -/
def gdKStepFullBCProg (N D : ℕ) (η : ℝ) (k : ℕ) : FullBCProg (N + 1) (D + 1) D :=
  .causalOut (gdPromptLiftLayer N D) (gdKStepPrimProg N D η k).toFullBCProg

/-- Evaluating `gdKStepFullBCProg` on `gdPrimInput A b x₀` produces `lsGDIterate A b η k x₀` in
row `N`. -/
theorem lsGDIterate_k_eq_fullBaseConv {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (k : ℕ) (x₀ : Fin D → ℝ) (c : Fin D) :
    (gdKStepFullBCProg N D η k).eval (gdPrimInput A b x₀) ⟨N, Nat.lt_succ_self N⟩ c =
      lsGDIterate A b η k x₀ c := by
  dsimp only [gdKStepFullBCProg]
  rw [FullBCProg.eval_causalOut, gdPromptLiftLayer_evalCausal, PrimProg.toFullBCProg_eval,
    lsGDIterate_k_eq_primComp]

/-- One-step `FullBaseConvLayer` program computing `lsGDIterate A b η 1 x₀` on `gdPrimInput`. -/
theorem lsGDIterate_one_eq_fullBaseConv {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (η : ℝ) (x₀ : Fin D → ℝ) (c : Fin D) :
    (gdKStepFullBCProg N D η 1).eval (gdPrimInput A b x₀) ⟨N, Nat.lt_succ_self N⟩ c =
      lsGDIterate A b η 1 x₀ c :=
  lsGDIterate_k_eq_fullBaseConv A b η 1 x₀ c

/-! ### 4. Newton–Schulz Iteration via Primitive Composition (`app:primitives_newtons`) -/

/-- Unaugmented `(N + D) × (D + 1)` input prompt `[A | b; M₀ | 0]` (`app:primitives_newtons`). -/
def nsPrimInput {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin (N + D)) (Fin (D + 1)) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.1 < N then
      if hc : c.1 < D then A ⟨r.1, hr⟩ ⟨c.1, hc⟩ else b ⟨r.1, hr⟩
    else
      if hc : c.1 < D then M₀ ⟨r.1 - N, by have := r.isLt; omega⟩ ⟨c.1, hc⟩ else 0

@[simp, grind =] theorem nsPrimInput_apply {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) (r : Fin (N + D)) (c : Fin (D + 1)) :
    nsPrimInput A b M₀ r c =
      if hr : r.1 < N then
        if hc : c.1 < D then A ⟨r.1, hr⟩ ⟨c.1, hc⟩ else b ⟨r.1, hr⟩
      else
        if hc : c.1 < D then M₀ ⟨r.1 - N, by have := r.isLt; omega⟩ ⟨c.1, hc⟩ else 0 := by rfl

/-- Constant-`1`-augmented `(N + D) × (D + 2)` prompt adding indicator `1` at the final row
`(N + D - 1, D + 1)` when `1 ≤ D`. -/
def nsPrimPrompt {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin (N + D)) (Fin (D + 2)) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.1 < D + 1 then nsPrimInput A b M₀ r ⟨c.1, hc⟩
    else if r.1 + 1 = N + D then 1 else 0

@[simp, grind =] theorem nsPrimPrompt_apply {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (M₀ : Matrix (Fin D) (Fin D) ℝ) (r : Fin (N + D)) (c : Fin (D + 2)) :
    nsPrimPrompt A b M₀ r c =
      if hc : c.1 < D + 1 then nsPrimInput A b M₀ r ⟨c.1, hc⟩
      else if r.1 + 1 = N + D then 1 else 0 := by rfl

/-- Single-layer `FullBaseConvLayer` lifting `nsPrimInput` to `nsPrimPrompt`. -/
def nsPromptLiftLayer (N D : ℕ) : FullBaseConvLayer (N + D) (D + 1) (D + 1) (D + 2) :=
  { wGate := 1, bGate := 0, wIn := 0, bIn := 0, h := 0, bConv := Matrix.of fun _ _ ↦ 1,
    wOut := Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0,
    bOut := Matrix.of fun r c ↦ if c.1 = D + 1 ∧ r.1 + 1 = N + D then 1 else 0 }

theorem nsPromptLiftLayer_evalCausal {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) :
    (nsPromptLiftLayer N D).evalCausal (nsPrimInput A b M₀) = nsPrimPrompt A b M₀ := by
  ext r c
  rw [FullBaseConvLayer.evalCausal_apply, nsPrimPrompt_apply]
  dsimp only [nsPromptLiftLayer]
  have h1 : Matrix.hadamard (nsPrimInput A b M₀ * (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) + 0)
      (acyclicConv (0 : Matrix (Fin (N + D)) (Fin (D + 1)) ℝ)
        (nsPrimInput A b M₀ * (0 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) + 0) +
        Matrix.of fun _ _ ↦ (1 : ℝ)) =
      nsPrimInput A b M₀ := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [h1, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  by_cases hc : c.1 < D + 1
  · rw [Finset.sum_eq_single ⟨c.1, hc⟩]
    · simp [hc, show c.1 ≠ D + 1 by omega]
    · intro k _ hk; simp [show k.1 ≠ c.1 from fun h ↦ hk (Fin.ext h)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · have hc_eq : c.1 = D + 1 := by have := c.isLt; omega
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [show k.1 ≠ c.1 by omega]), zero_add,
      dite_eq_right hc, hc_eq]
    simp

private def nsPackReadH (N D : ℕ) :
    Matrix (Fin (D + 2)) (Fin (D + 2 + (N + D) * D)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 < D + 2 then (if r.1 = c.1 then 1 else 0)
    else if (c.1 - (D + 2)) % D = r.1 then 1 else 0

private def nsGatherRows {N D : ℕ} (hD : 1 ≤ D) :
    (m : ℕ) → m ≤ N + D →
      PrimProg (N + D) (D + 2 + (N + D) * D) (D + 2 + (N + D) * D)
  | 0, _ => .nil _
  | m + 1, hm =>
      (nsGatherRows hD m (Nat.le_of_succ_le hm)).comp
        (.readSlice ⟨m, by omega⟩ ⟨N + D - 1, by omega⟩ (D + 2 + m * D) D
          (by
            have hle : (m + 1) * D ≤ (N + D) * D := Nat.mul_le_mul_right D hm
            rw [Nat.add_one_mul] at hle; omega)
          (.nil _) rfl)

private def nsPackedState {N D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin N) (Fin D) ℝ) (b : Fin N → ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) (m : ℕ) (hm : m ≤ N + D) :
    Matrix (Fin (N + D)) (Fin (D + 2 + (N + D) * D)) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.1 < D + 2 then nsPrimPrompt A b M₀ r ⟨c.1, hc⟩
    else
      let off := c.1 - (D + 2)
      let blk := off / D
      let pos := off % D
      if hblk : r.1 + 1 = N + D ∧ blk < m then
        nsPrimInput A b M₀ ⟨blk, lt_of_lt_of_le hblk.2 hm⟩
          ⟨pos, Nat.lt_succ_of_lt (Nat.mod_lt _ hD)⟩
      else
        nsPrimInput A b M₀ r ⟨pos, Nat.lt_succ_of_lt (Nat.mod_lt _ hD)⟩

private theorem nsGatherRows_eval {N D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (M₀ : Matrix (Fin D) (Fin D) ℝ) (m : ℕ) (hm : m ≤ N + D) :
    (nsGatherRows hD m hm).eval (linearPrim (nsPackReadH N D) (nsPrimPrompt A b M₀)) =
      nsPackedState hD A b M₀ m hm := by
  induction m with
  | zero =>
      ext r c; rw [nsGatherRows, PrimProg.eval_nil]
      simp only [linearPrim_apply, nsPackReadH, nsPackedState, Matrix.mul_apply, Matrix.of_apply]
      by_cases hc : c.1 < D + 2
      · rw [dite_eq_left hc, Finset.sum_eq_single ⟨c.1, hc⟩]
        · simp [hc]
        · intro k _ hk; simp [hc, show k.1 ≠ c.1 from fun h ↦ hk (Fin.ext h)]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [dite_eq_right hc]
        have hpos_lt : (c.1 - (D + 2)) % D < D := Nat.mod_lt _ hD
        rw [Finset.sum_eq_single ⟨(c.1 - (D + 2)) % D, by omega⟩]
        · have hnot : ¬ (r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < 0) :=
            fun h ↦ Nat.not_lt_zero _ h.2
          rw [ite_eq_right hc, ite_eq_left rfl, mul_one, nsPrimPrompt_apply,
            dite_eq_left (Nat.lt_succ_of_lt hpos_lt), dite_eq_right hnot]
        · intro k _ hk
          have hne : (c.1 - (D + 2)) % D ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          simp [hc, hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ m ih =>
      rw [nsGatherRows, PrimProg.eval_comp, ih (Nat.le_of_succ_le hm)]
      ext r c
      rw [PrimProg.eval_readSlice, PrimProg.eval_nil, readSlicePrim_apply,
        nsPackedState, nsPackedState]
      simp only [Matrix.of_apply]
      by_cases hc : c.1 < D + 2
      · have hnot : ¬ (D + 2 + m * D ≤ c.1 ∧ c.1 < D + 2 + m * D + D) := by omega
        simp [hc, hnot]
      · simp only [hc, ↓reduceDIte]
        by_cases hhit : r = ⟨N + D - 1, by omega⟩ ∧
            D + 2 + m * D ≤ c.1 ∧ c.1 < D + 2 + m * D + D
        · have hrL : r.1 + 1 = N + D := by
            have := congrArg Fin.val hhit.1; dsimp at this; omega
          have hq : (c.1 - (D + 2)) / D = m := by
            have h1 : m * D ≤ c.1 - (D + 2) := by omega
            have h2 : c.1 - (D + 2) < (m + 1) * D := by rw [Nat.add_one_mul]; omega
            rw [← Nat.le_div_iff_mul_le hD] at h1
            rw [← Nat.div_lt_iff_lt_mul hD] at h2
            omega
          have hnot_m : ¬ (m + 1 = N + D ∧ (c.1 - (D + 2)) / D < m) := by rw [hq]; omega
          have hblk_rhs : r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m + 1 :=
            ⟨hrL, by rw [hq]; exact Nat.lt_succ_self m⟩
          rw [ite_eq_left hhit, dite_eq_right hnot_m, dite_eq_left hblk_rhs]
          simp [hq]
        · rw [ite_eq_right hhit]
          by_cases hrL : r.1 + 1 = N + D
          · have hneq_blk : (c.1 - (D + 2)) / D ≠ m := by
              intro hdiv; apply hhit
              refine ⟨Fin.ext (by dsimp; omega), ?_, ?_⟩
              · have h1 := Nat.div_mul_le_self (c.1 - (D + 2)) D
                rw [hdiv] at h1; omega
              · have h2 : (c.1 - (D + 2)) / D < m + 1 := by omega
                rw [Nat.div_lt_iff_lt_mul hD, Nat.add_one_mul] at h2; omega
            have hiff : (c.1 - (D + 2)) / D < m + 1 ↔ (c.1 - (D + 2)) / D < m := by omega
            by_cases hlt : (c.1 - (D + 2)) / D < m
            · have h1 : r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m := ⟨hrL, hlt⟩
              have h2 : r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m + 1 := ⟨hrL, hiff.mpr hlt⟩
              simp only [h1, h2]
            · have h1 : ¬ (r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m) := fun h ↦ hlt h.2
              have h2 : ¬ (r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m + 1) :=
                fun h ↦ hlt (hiff.mp h.2)
              simp only [h1, h2, ↓reduceDIte]
          · have h1 : ¬ (r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m) := fun h ↦ hrL h.1
            have h2 : ¬ (r.1 + 1 = N + D ∧ (c.1 - (D + 2)) / D < m + 1) := fun h ↦ hrL h.1
            simp only [h1, h2, ↓reduceDIte]

private def IsNSCompactRow {N D : ℕ} (A : Matrix (Fin N) (Fin D) ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) (v : Fin (1 + D * D + N * D) → ℝ) : Prop :=
  v ⟨0, by omega⟩ = 1 ∧
  (∀ i j : Fin D, v ⟨1 + i.1 * D + j.1, by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; omega⟩ = M₀ i j) ∧
  (∀ (k : Fin N) (i : Fin D), v ⟨1 + D * D + k.1 * D + i.1, by
    have : (k.1 + 1) * D ≤ N * D := Nat.mul_le_mul_right D k.isLt
    rw [Nat.add_one_mul] at this; omega⟩ = A k i)

private def IsNSMatRow {D : ℕ} (M₀ X : Matrix (Fin D) (Fin D) ℝ)
    (v : Fin (1 + D * D + D * D) → ℝ) : Prop :=
  v ⟨0, by omega⟩ = 1 ∧
  (∀ i j : Fin D, v ⟨1 + i.1 * D + j.1, by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; omega⟩ = M₀ i j) ∧
  (∀ i j : Fin D, v ⟨1 + D * D + i.1 * D + j.1, by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; omega⟩ = X i j)

private def nsCompactH (N D : ℕ) :
    Matrix (Fin (D + 2 + (N + D) * D)) (Fin (1 + D * D + N * D)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 = 0 then (if r.1 = D + 1 then 1 else 0)
    else if c.1 < 1 + D * D then (if r.1 = D + 2 + N * D + (c.1 - 1) then 1 else 0)
    else if r.1 = D + 2 + (c.1 - (1 + D * D)) then 1 else 0

private def nsGramPrepH (N D : ℕ) :
    let Wg := 1 + D * D + D * D * N
    Matrix (Fin (1 + D * D + N * D)) (Fin (2 * Wg)) ℝ :=
  let Wg := 1 + D * D + D * D * N
  Matrix.of fun r c ↦
    if c.1 < 1 + D * D then (if r.1 = c.1 then 1 else 0)
    else if c.1 < Wg then
      let idx := c.1 - (1 + D * D)
      if r.1 = 1 + D * D + (idx % N) * D + (idx / N) / D then 1 else 0
    else if c.1 < Wg + (1 + D * D) then (if r.1 = 0 then 1 else 0)
    else
      let idx := c.1 - (Wg + (1 + D * D))
      if r.1 = 1 + D * D + (idx % N) * D + (idx / N) % D then 1 else 0

private def nsGramSumH (N D : ℕ) :
    Matrix (Fin (1 + D * D + D * D * N)) (Fin (1 + D * D + D * D)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 < 1 + D * D then (if r.1 = c.1 then 1 else 0)
    else if 1 + D * D ≤ r.1 ∧ (r.1 - (1 + D * D)) / N = c.1 - (1 + D * D) then 1 else 0

private def nsMatMulPrepH (D : ℕ) (leftIsM₀ : Bool) :
    let Wq := 1 + D * D + D * D * D
    Matrix (Fin (1 + D * D + D * D)) (Fin (2 * Wq)) ℝ :=
  let Wq := 1 + D * D + D * D * D
  Matrix.of fun r c ↦
    if c.1 < 1 + D * D then (if r.1 = c.1 then 1 else 0)
    else if c.1 < Wq then
      let idx := c.1 - (1 + D * D)
      let base := if leftIsM₀ then 1 else 1 + D * D
      if r.1 = base + ((idx / D) / D) * D + idx % D then 1 else 0
    else if c.1 < Wq + (1 + D * D) then (if r.1 = 0 then 1 else 0)
    else
      let idx := c.1 - (Wq + (1 + D * D))
      let base := if leftIsM₀ then 1 + D * D else 1
      if r.1 = base + (idx % D) * D + (idx / D) % D then 1 else 0

private def nsMatMulSumH (D : ℕ) :
    Matrix (Fin (1 + D * D + D * D * D)) (Fin (1 + D * D + D * D)) ℝ :=
  Matrix.of fun r c ↦
    if c.1 < 1 + D * D then (if r.1 = c.1 then 1 else 0)
    else if 1 + D * D ≤ r.1 ∧ (r.1 - (1 + D * D)) / D = c.1 - (1 + D * D) then 1 else 0

private def nsFinalH (D : ℕ) : Matrix (Fin (1 + D * D + D * D)) (Fin (D * D)) ℝ :=
  Matrix.of fun r c ↦
    (if r.1 = 1 + c.1 then 2 else 0) - (if r.1 = 1 + D * D + c.1 then 1 else 0)

private def nsGramProg (N D : ℕ) :
    PrimProg (N + D) (1 + D * D + N * D) (1 + D * D + D * D) :=
  let Wg := 1 + D * D + D * D * N
  .linear (nsGramPrepH N D)
    (.mul 0 Wg Wg (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul])
      (.linear (nsGramSumH N D) (.nil _)) rfl)

private def nsMatMulProg (N D : ℕ) (leftIsM₀ : Bool) :
    PrimProg (N + D) (1 + D * D + D * D) (1 + D * D + D * D) :=
  let Wq := 1 + D * D + D * D * D
  .linear (nsMatMulPrepH D leftIsM₀)
    (.mul 0 Wq Wq (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul])
      (.linear (nsMatMulSumH D) (.nil _)) rfl)

private theorem nsGramPrepH_lt {N D : ℕ} (c : Fin (2 * (1 + D * D + D * D * N)))
    (hc : c.1 < 1 + D * D) (r : Fin (1 + D * D + N * D)) :
    nsGramPrepH N D r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [nsGramPrepH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem nsGramPrepH_mid {N D : ℕ} (c : Fin (2 * (1 + D * D + D * D * N)))
    (hc1 : ¬ c.1 < 1 + D * D) (hc2 : c.1 < 1 + D * D + D * D * N)
    (r : Fin (1 + D * D + N * D)) :
    nsGramPrepH N D r c =
      let idx := c.1 - (1 + D * D)
      if r.1 = 1 + D * D + (idx % N) * D + (idx / N) / D then 1 else 0 := by
  dsimp only [nsGramPrepH]; rw [Matrix.of_apply, ite_eq_right hc1, ite_eq_left hc2]

private theorem nsGramPrepH_one {N D : ℕ} (c : Fin (2 * (1 + D * D + D * D * N)))
    (hc1 : ¬ c.1 < 1 + D * D + D * D * N)
    (hc2 : c.1 < 1 + D * D + D * D * N + (1 + D * D))
    (r : Fin (1 + D * D + N * D)) :
    nsGramPrepH N D r c = if r.1 = 0 then 1 else 0 := by
  dsimp only [nsGramPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right hc1, ite_eq_left hc2]

private theorem nsGramPrepH_hi {N D : ℕ} (c : Fin (2 * (1 + D * D + D * D * N)))
    (hc : 1 + D * D + D * D * N + (1 + D * D) ≤ c.1)
    (r : Fin (1 + D * D + N * D)) :
    nsGramPrepH N D r c =
      let idx := c.1 - (1 + D * D + D * D * N + (1 + D * D))
      if r.1 = 1 + D * D + (idx % N) * D + (idx / N) % D then 1 else 0 := by
  dsimp only [nsGramPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem nsGramSumH_lt {N D : ℕ} (c : Fin (1 + D * D + D * D))
    (hc : c.1 < 1 + D * D) (r : Fin (1 + D * D + D * D * N)) :
    nsGramSumH N D r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [nsGramSumH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem nsGramProg_row {N D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin N) (Fin D) ℝ)
    (M₀ : Matrix (Fin D) (Fin D) ℝ) (r₀ : Fin (N + D))
    (u : Matrix (Fin (N + D)) (Fin (1 + D * D + N * D)) ℝ)
    (hu : IsNSCompactRow A M₀ (u r₀)) :
    IsNSMatRow M₀ (Aᵀ * A) ((nsGramProg N D).eval u r₀) := by
  let Wg := 1 + D * D + D * D * N
  let u₁ := linearPrim (nsGramPrepH N D) u
  let u₂ := multiplyPrim 0 Wg Wg
    (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul]) u₁
  let u₃ := linearPrim (nsGramSumH N D) u₂
  have hu₃ : (nsGramProg N D).eval u = u₃ := by
    dsimp only [nsGramProg, u₃, u₂, u₁]
    rw [PrimProg.eval_linear, PrimProg.eval_mul, PrimProg.eval_linear, PrimProg.eval_nil]
  have hu₂_lt : ∀ c : Fin (1 + D * D),
      u₂ r₀ ⟨c.1, by have := c.isLt; dsimp only [Wg]; omega⟩ =
        u r₀ ⟨c.1, by have := c.isLt; omega⟩ := fun c ↦ by
    dsimp only [u₂]; rw [multiplyPrim_apply]; simp only [Nat.zero_add]
    have hL : u₁ r₀ ⟨c.1, by have := c.isLt; omega⟩ = u r₀ ⟨c.1, by have := c.isLt; omega⟩ :=
      linearPrim_row_unit_val _ u r₀ _ ⟨c.1, by have := c.isLt; omega⟩ (nsGramPrepH_lt _ c.isLt)
    have hR : u₁ r₀ ⟨Wg + c.1, by have := c.isLt; dsimp only [Wg]; omega⟩ = 1 := by
      rw [← hu.1]
      exact linearPrim_row_unit_val _ u r₀ _ ⟨0, by omega⟩
        (nsGramPrepH_one _ (by dsimp only [Wg]; omega) (by have := c.isLt; dsimp only [Wg]; omega))
    rw [hL, hR, mul_one]
  have hu₂_prod : ∀ i j : Fin D, ∀ k : Fin N,
      let idx := (i.1 * D + j.1) * N + k.1
      have hidx : idx < D * D * N := by
        have h1 : i.1 * D + j.1 < D * D := by
          have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
          rw [Nat.add_one_mul] at this; have := j.isLt; omega
        have h2 : ((i.1 * D + j.1) + 1) * N ≤ D * D * N := Nat.mul_le_mul_right N h1
        rw [Nat.add_one_mul] at h2; omega
      u₂ r₀ ⟨1 + D * D + idx, by dsimp only [Wg]; omega⟩ = A k i * A k j := by
    intro i j k idx hidx
    have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
    have hij : i.1 * D + j.1 < D * D := by
      have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
      rw [Nat.add_one_mul] at this; have := j.isLt; omega
    have hdivN : idx / N = i.1 * D + j.1 := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmodN : idx % N = k.1 := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hdivD : (idx / N) / D = i.1 := by
      rw [hdivN, Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmodD : (idx / N) % D = j.1 := by
      rw [hdivN, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only [u₂]; rw [multiplyPrim_apply]; simp only [Nat.zero_add]
    have hlt1 : ¬ 1 + D * D + idx < 1 + D * D := by omega
    have hlt2 : 1 + D * D + idx < 1 + D * D + D * D * N := by omega
    have hL : u₁ r₀ ⟨1 + D * D + idx, by omega⟩ = A k i := by
      rw [← hu.2.2 k i]
      refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + D * D + k.1 * D + i.1, by
          have : (k.1 + 1) * D ≤ N * D := Nat.mul_le_mul_right D k.isLt
          rw [Nat.add_one_mul] at this; omega⟩ fun r ↦ ?_
      rw [nsGramPrepH_mid _ hlt1 hlt2]; dsimp only
      rw [show 1 + D * D + idx - (1 + D * D) = idx by omega, hmodN, hdivD]
    have hR : u₁ r₀ ⟨Wg + (1 + D * D + idx), by dsimp only [Wg]; omega⟩ = A k j := by
      rw [← hu.2.2 k j]
      refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + D * D + k.1 * D + j.1, by
          have : (k.1 + 1) * D ≤ N * D := Nat.mul_le_mul_right D k.isLt
          rw [Nat.add_one_mul] at this; omega⟩ fun r ↦ ?_
      rw [nsGramPrepH_hi _ (by dsimp only [Wg]; omega)]; dsimp only
      rw [show Wg + (1 + D * D + idx) - (1 + D * D + D * D * N + (1 + D * D)) = idx by
        dsimp only [Wg]; omega, hmodN, hmodD]
    rw [hL, hR]
  have hKeep : ∀ c : Fin (1 + D * D),
      u₃ r₀ ⟨c.1, by have := c.isLt; omega⟩ = u r₀ ⟨c.1, by have := c.isLt; omega⟩ := fun c ↦ by
    have h1 := linearPrim_row_unit_val (nsGramSumH N D) u₂ r₀
      ⟨c.1, by have := c.isLt; omega⟩ ⟨c.1, by have := c.isLt; omega⟩ (nsGramSumH_lt _ c.isLt)
    dsimp only [u₃]; rw [h1, hu₂_lt c]
  rw [hu₃]
  refine ⟨(hKeep ⟨0, by omega⟩).trans hu.1, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (hKeep ⟨1 + i.1 * D + j.1, by
      have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
      rw [Nat.add_one_mul] at this; omega⟩).trans (hu.2.1 i j)
  dsimp only [u₃]; rw [linearPrim_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hij : i.1 * D + j.1 < D * D := by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; have := j.isLt; omega
  have hc_ge : ¬ 1 + D * D + i.1 * D + j.1 < 1 + D * D := by omega
  have hsub_eq : 1 + D * D + i.1 * D + j.1 - (1 + D * D) = i.1 * D + j.1 := by omega
  simp only [nsGramSumH, Matrix.of_apply, hc_ge, ↓reduceIte, hsub_eq]
  rw [← Finset.sum_filter_of_ne (p := fun r : Fin Wg ↦
    1 + D * D ≤ r.1 ∧ (r.1 - (1 + D * D)) / N = i.1 * D + j.1)
    fun r _ h ↦ by_contra fun hn ↦ h (by simp [hn])]
  symm
  refine Finset.sum_bij (fun (k : Fin N) _ ↦
      ⟨1 + D * D + ((i.1 * D + j.1) * N + k.1), by
        have : ((i.1 * D + j.1) + 1) * N ≤ D * D * N := Nat.mul_le_mul_right N hij
        rw [Nat.add_one_mul] at this; dsimp only [Wg]; omega⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      dsimp; rw [show 1 + D * D + ((i.1 * D + j.1) * N + k.1) - (1 + D * D) =
        (i.1 * D + j.1) * N + k.1 by omega, Nat.mul_comm,
        Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.div_eq_of_lt k.isLt, add_zero]⟩)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    (fun r hr ↦ by
      have hr' := (Finset.mem_filter.mp hr).2
      have hN : 0 < N := by
        by_contra h0; have hN0 : N = 0 := by omega
        have hlt : r.1 < Wg := r.isLt
        have hWg : Wg = 1 + D * D := by dsimp only [Wg]; rw [hN0, mul_zero, add_zero]
        omega
      refine ⟨⟨(r.1 - (1 + D * D)) % N, Nat.mod_lt _ hN⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdiv := Nat.div_add_mod (r.1 - (1 + D * D)) N
      dsimp; rw [hr'.2, Nat.mul_comm] at hdiv; omega)
    (fun k _ ↦ by
      have hdiv : (1 + D * D + ((i.1 * D + j.1) * N + k.1) - (1 + D * D)) / N =
          i.1 * D + j.1 := by
        rw [show 1 + D * D + ((i.1 * D + j.1) * N + k.1) - (1 + D * D) =
          (i.1 * D + j.1) * N + k.1 by omega, Nat.mul_comm,
          Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.div_eq_of_lt k.isLt, add_zero]
      have hcond : 1 + D * D ≤ 1 + D * D + ((i.1 * D + j.1) * N + k.1) ∧
          (1 + D * D + ((i.1 * D + j.1) * N + k.1) - (1 + D * D)) / N = i.1 * D + j.1 :=
        ⟨Nat.le_add_right _ _, hdiv⟩
      rw [ite_eq_left hcond, mul_one, hu₂_prod i j k, Matrix.transpose_apply])

private theorem nsMatMulPrepH_lt {D : ℕ} {leftIsM₀ : Bool} (c : Fin (2 * (1 + D * D + D * D * D)))
    (hc : c.1 < 1 + D * D) (r : Fin (1 + D * D + D * D)) :
    nsMatMulPrepH D leftIsM₀ r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [nsMatMulPrepH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem nsMatMulPrepH_mid {D : ℕ} {leftIsM₀ : Bool} (c : Fin (2 * (1 + D * D + D * D * D)))
    (hc1 : ¬ c.1 < 1 + D * D) (hc2 : c.1 < 1 + D * D + D * D * D)
    (r : Fin (1 + D * D + D * D)) :
    nsMatMulPrepH D leftIsM₀ r c =
      let idx := c.1 - (1 + D * D)
      let base := if leftIsM₀ then 1 else 1 + D * D
      if r.1 = base + ((idx / D) / D) * D + idx % D then 1 else 0 := by
  dsimp only [nsMatMulPrepH]; rw [Matrix.of_apply, ite_eq_right hc1, ite_eq_left hc2]

private theorem nsMatMulPrepH_one {D : ℕ} {leftIsM₀ : Bool} (c : Fin (2 * (1 + D * D + D * D * D)))
    (hc1 : ¬ c.1 < 1 + D * D + D * D * D)
    (hc2 : c.1 < 1 + D * D + D * D * D + (1 + D * D))
    (r : Fin (1 + D * D + D * D)) :
    nsMatMulPrepH D leftIsM₀ r c = if r.1 = 0 then 1 else 0 := by
  dsimp only [nsMatMulPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right hc1, ite_eq_left hc2]

private theorem nsMatMulPrepH_hi {D : ℕ} {leftIsM₀ : Bool} (c : Fin (2 * (1 + D * D + D * D * D)))
    (hc : 1 + D * D + D * D * D + (1 + D * D) ≤ c.1)
    (r : Fin (1 + D * D + D * D)) :
    nsMatMulPrepH D leftIsM₀ r c =
      let idx := c.1 - (1 + D * D + D * D * D + (1 + D * D))
      let base := if leftIsM₀ then 1 + D * D else 1
      if r.1 = base + (idx % D) * D + (idx / D) % D then 1 else 0 := by
  dsimp only [nsMatMulPrepH]
  rw [Matrix.of_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem nsMatMulSumH_lt {D : ℕ} (c : Fin (1 + D * D + D * D))
    (hc : c.1 < 1 + D * D) (r : Fin (1 + D * D + D * D * D)) :
    nsMatMulSumH D r c = if r.1 = c.1 then 1 else 0 := by
  dsimp only [nsMatMulSumH]; rw [Matrix.of_apply, ite_eq_left hc]

private theorem nsMatMulProg_row {N D : ℕ} (hD : 1 ≤ D) (M₀ X : Matrix (Fin D) (Fin D) ℝ)
    (leftIsM₀ : Bool) (r₀ : Fin (N + D))
    (u : Matrix (Fin (N + D)) (Fin (1 + D * D + D * D)) ℝ)
    (hu : IsNSMatRow M₀ X (u r₀)) :
    IsNSMatRow M₀ (if leftIsM₀ then M₀ * X else X * M₀)
      ((nsMatMulProg N D leftIsM₀).eval u r₀) := by
  let Wq := 1 + D * D + D * D * D
  let u₁ := linearPrim (nsMatMulPrepH D leftIsM₀) u
  let u₂ := multiplyPrim 0 Wq Wq
    (by rw [zero_add, two_mul]; exact Nat.le_add_right _ _) (by rw [two_mul]) u₁
  let u₃ := linearPrim (nsMatMulSumH D) u₂
  have hu₃ : (nsMatMulProg N D leftIsM₀).eval u = u₃ := by
    dsimp only [nsMatMulProg, u₃, u₂, u₁]
    rw [PrimProg.eval_linear, PrimProg.eval_mul, PrimProg.eval_linear, PrimProg.eval_nil]
  have hu₂_lt : ∀ c : Fin (1 + D * D),
      u₂ r₀ ⟨c.1, by have := c.isLt; dsimp only [Wq]; omega⟩ =
        u r₀ ⟨c.1, by have := c.isLt; omega⟩ := fun c ↦ by
    dsimp only [u₂]; rw [multiplyPrim_apply]; simp only [Nat.zero_add]
    have hL : u₁ r₀ ⟨c.1, by have := c.isLt; omega⟩ = u r₀ ⟨c.1, by have := c.isLt; omega⟩ :=
      linearPrim_row_unit_val _ u r₀ _ ⟨c.1, by have := c.isLt; omega⟩ (nsMatMulPrepH_lt _ c.isLt)
    have hR : u₁ r₀ ⟨Wq + c.1, by have := c.isLt; dsimp only [Wq]; omega⟩ = 1 := by
      rw [← hu.1]
      exact linearPrim_row_unit_val _ u r₀ _ ⟨0, by omega⟩
        (nsMatMulPrepH_one _ (by dsimp only [Wq]; omega)
          (by have := c.isLt; dsimp only [Wq]; omega))
    rw [hL, hR, mul_one]
  have hu₂_prod : ∀ i j t : Fin D,
      let idx := (i.1 * D + j.1) * D + t.1
      have hidx : idx < D * D * D := by
        have h1 : i.1 * D + j.1 < D * D := by
          have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
          rw [Nat.add_one_mul] at this; have := j.isLt; omega
        have h2 : ((i.1 * D + j.1) + 1) * D ≤ D * D * D := Nat.mul_le_mul_right D h1
        rw [Nat.add_one_mul] at h2; omega
      u₂ r₀ ⟨1 + D * D + idx, by dsimp only [Wq]; omega⟩ =
        (if leftIsM₀ then M₀ i t * X t j else X i t * M₀ t j) := by
    intro i j t idx hidx
    have hdivD : idx / D = i.1 * D + j.1 := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt t.isLt, add_zero]
    have hmodD : idx % D = t.1 := by
      dsimp [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hdivD2 : (idx / D) / D = i.1 := by
      rw [hdivD, Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmodD2 : (idx / D) % D = j.1 := by
      rw [hdivD, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hi_bd : i.1 * D + t.1 < D * D := by
      have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
      rw [Nat.add_one_mul] at this; have := t.isLt; omega
    have ht_bd : t.1 * D + j.1 < D * D := by
      have : (t.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D t.isLt
      rw [Nat.add_one_mul] at this; have := j.isLt; omega
    dsimp only [u₂]; rw [multiplyPrim_apply]; simp only [Nat.zero_add]
    have hlt1 : ¬ 1 + D * D + idx < 1 + D * D := by omega
    have hlt2 : 1 + D * D + idx < 1 + D * D + D * D * D := by omega
    cases leftIsM₀
    · have hL : u₁ r₀ ⟨1 + D * D + idx, by omega⟩ = X i t := by
        rw [← hu.2.2 i t]
        refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + D * D + i.1 * D + t.1, by omega⟩ fun r ↦ ?_
        rw [nsMatMulPrepH_mid _ hlt1 hlt2]; dsimp only
        rw [show 1 + D * D + idx - (1 + D * D) = idx by omega, hdivD2, hmodD,
          ite_eq_right Bool.false_ne_true]
      have hR : u₁ r₀ ⟨Wq + (1 + D * D + idx), by dsimp only [Wq]; omega⟩ = M₀ t j := by
        rw [← hu.2.1 t j]
        refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + t.1 * D + j.1, by omega⟩ fun r ↦ ?_
        rw [nsMatMulPrepH_hi _ (by dsimp only [Wq]; omega)]; dsimp only
        rw [show Wq + (1 + D * D + idx) - (1 + D * D + D * D * D + (1 + D * D)) = idx by
          dsimp only [Wq]; omega, hmodD, hmodD2, ite_eq_right Bool.false_ne_true]
      rw [hL, hR]; rfl
    · have hL : u₁ r₀ ⟨1 + D * D + idx, by omega⟩ = M₀ i t := by
        rw [← hu.2.1 i t]
        refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + i.1 * D + t.1, by omega⟩ fun r ↦ ?_
        rw [nsMatMulPrepH_mid _ hlt1 hlt2]; dsimp only
        rw [show 1 + D * D + idx - (1 + D * D) = idx by omega, hdivD2, hmodD, ite_eq_left rfl]
      have hR : u₁ r₀ ⟨Wq + (1 + D * D + idx), by dsimp only [Wq]; omega⟩ = X t j := by
        rw [← hu.2.2 t j]
        refine linearPrim_row_unit_val _ u r₀ _ ⟨1 + D * D + t.1 * D + j.1, by omega⟩ fun r ↦ ?_
        rw [nsMatMulPrepH_hi _ (by dsimp only [Wq]; omega)]; dsimp only
        rw [show Wq + (1 + D * D + idx) - (1 + D * D + D * D * D + (1 + D * D)) = idx by
          dsimp only [Wq]; omega, hmodD, hmodD2, ite_eq_left rfl]
      rw [hL, hR]; rfl
  have hKeep : ∀ c : Fin (1 + D * D),
      u₃ r₀ ⟨c.1, by have := c.isLt; omega⟩ = u r₀ ⟨c.1, by have := c.isLt; omega⟩ := fun c ↦ by
    have h1 := linearPrim_row_unit_val (nsMatMulSumH D) u₂ r₀
      ⟨c.1, by have := c.isLt; omega⟩ ⟨c.1, by have := c.isLt; omega⟩ (nsMatMulSumH_lt _ c.isLt)
    dsimp only [u₃]; rw [h1, hu₂_lt c]
  rw [hu₃]
  refine ⟨(hKeep ⟨0, by omega⟩).trans hu.1, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (hKeep ⟨1 + i.1 * D + j.1, by
      have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
      rw [Nat.add_one_mul] at this; omega⟩).trans (hu.2.1 i j)
  dsimp only [u₃]; rw [linearPrim_apply, Matrix.mul_apply]
  have hij : i.1 * D + j.1 < D * D := by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; have := j.isLt; omega
  have hc_ge : ¬ 1 + D * D + i.1 * D + j.1 < 1 + D * D := by omega
  have hsub_eq : 1 + D * D + i.1 * D + j.1 - (1 + D * D) = i.1 * D + j.1 := by omega
  simp only [nsMatMulSumH, Matrix.of_apply, hc_ge, ↓reduceIte, hsub_eq]
  rw [← Finset.sum_filter_of_ne (p := fun r : Fin Wq ↦
    1 + D * D ≤ r.1 ∧ (r.1 - (1 + D * D)) / D = i.1 * D + j.1)
    fun r _ h ↦ by_contra fun hn ↦ h (by simp [hn])]
  have hRHS : (if leftIsM₀ then M₀ * X else X * M₀) i j =
      ∑ t : Fin D, (if leftIsM₀ then M₀ i t * X t j else X i t * M₀ t j) := by
    cases leftIsM₀ <;> simp [Matrix.mul_apply]
  rw [hRHS]; symm
  refine Finset.sum_bij (fun (t : Fin D) _ ↦
      ⟨1 + D * D + ((i.1 * D + j.1) * D + t.1), by
        have : ((i.1 * D + j.1) + 1) * D ≤ D * D * D := Nat.mul_le_mul_right D hij
        rw [Nat.add_one_mul] at this; dsimp only [Wq]; omega⟩)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
      dsimp; rw [show 1 + D * D + ((i.1 * D + j.1) * D + t.1) - (1 + D * D) =
        (i.1 * D + j.1) * D + t.1 by omega, Nat.mul_comm, Nat.mul_add_div hD,
        Nat.div_eq_of_lt t.isLt, add_zero]⟩)
    (fun t₁ _ t₂ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    (fun r hr ↦ by
      have hr' := (Finset.mem_filter.mp hr).2
      refine ⟨⟨(r.1 - (1 + D * D)) % D, Nat.mod_lt _ hD⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdiv := Nat.div_add_mod (r.1 - (1 + D * D)) D
      dsimp; rw [hr'.2, Nat.mul_comm] at hdiv; omega)
    (fun t _ ↦ by
      have hdiv : (1 + D * D + ((i.1 * D + j.1) * D + t.1) - (1 + D * D)) / D =
          i.1 * D + j.1 := by
        rw [show 1 + D * D + ((i.1 * D + j.1) * D + t.1) - (1 + D * D) =
          (i.1 * D + j.1) * D + t.1 by omega, Nat.mul_comm, Nat.mul_add_div hD,
          Nat.div_eq_of_lt t.isLt, add_zero]
      have hcond : 1 + D * D ≤ 1 + D * D + ((i.1 * D + j.1) * D + t.1) ∧
          (1 + D * D + ((i.1 * D + j.1) * D + t.1) - (1 + D * D)) / D = i.1 * D + j.1 :=
        ⟨Nat.le_add_right _ _, hdiv⟩
      rw [ite_eq_left hcond, mul_one, hu₂_prod i j t])

/-- Complete primitive program implementing one step of Newton–Schulz `newtonSchulzStep A M₀`
on `nsPrimPrompt A b M₀` (`app:primitives_newtons`) when `1 ≤ D`. -/
def nsStepPrimProg (N D : ℕ) (hD : 1 ≤ D) : PrimProg (N + D) (D + 2) (D * D) :=
  .linear (nsPackReadH N D)
    ((nsGatherRows hD (N + D) le_rfl).comp
      (.linear (nsCompactH N D)
        ((nsGramProg N D).comp
          ((nsMatMulProg N D false).comp
            ((nsMatMulProg N D true).comp
              (.linear (nsFinalH D) (.nil _)))))))

/-- `nsStepPrimProg` computes `flatten(newtonSchulzStep A M₀)` in row `N + D - 1`
(`app:primitives_newtons`). -/
theorem newtonSchulzStep_eq_primComp {N D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (M₀ : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    (nsStepPrimProg N D hD).eval (nsPrimPrompt A b M₀) ⟨N + D - 1, by omega⟩
        ⟨i.1 * D + j.1, by
          have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
          rw [Nat.add_one_mul] at this; omega⟩ =
      newtonSchulzStep A M₀ i j := by
  let lastRow : Fin (N + D) := ⟨N + D - 1, by omega⟩
  have hComp : IsNSCompactRow A M₀ (linearPrim (nsCompactH N D)
      (nsPackedState hD A b M₀ (N + D) le_rfl) lastRow) := by
    refine ⟨?_, fun i' j' ↦ ?_, fun k' i' ↦ ?_⟩
    · have h1 := linearPrim_row_unit_val (nsCompactH N D)
        (nsPackedState hD A b M₀ (N + D) le_rfl) lastRow ⟨0, by omega⟩ ⟨D + 1, by omega⟩
        fun r ↦ by dsimp only [nsCompactH]; rw [Matrix.of_apply, ite_eq_left rfl]
      have hlt_c : (⟨D + 1, by omega⟩ : Fin (D + 2 + (N + D) * D)).1 < D + 2 := by dsimp; omega
      have hnot_c : ¬ (⟨D + 1, by omega⟩ : Fin (D + 2)).1 < D + 1 := by dsimp; omega
      have hlast : lastRow.1 + 1 = N + D := by dsimp [lastRow]; omega
      rw [h1, nsPackedState, Matrix.of_apply, dite_eq_left hlt_c, nsPrimPrompt_apply,
        dite_eq_right hnot_c, ite_eq_left hlast]
    · have hbd : i'.1 * D + j'.1 < D * D := by
        have : (i'.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i'.isLt
        rw [Nat.add_one_mul] at this; omega
      have h1 := linearPrim_row_unit_val (nsCompactH N D)
        (nsPackedState hD A b M₀ (N + D) le_rfl) lastRow
        ⟨1 + i'.1 * D + j'.1, by omega⟩
        ⟨D + 2 + N * D + (i'.1 * D + j'.1), by
          have : (N + D) * D = N * D + D * D := Nat.add_mul N D D; omega⟩
        fun r ↦ by
          dsimp only [nsCompactH]; rw [Matrix.of_apply]
          rw [ite_eq_right (by omega : 1 + i'.1 * D + j'.1 ≠ 0),
            ite_eq_left (by omega : 1 + i'.1 * D + j'.1 < 1 + D * D),
            show 1 + i'.1 * D + j'.1 - 1 = i'.1 * D + j'.1 by omega]
      have hdiv : (N * D + (i'.1 * D + j'.1)) / D = N + i'.1 := by
        rw [show N * D + (i'.1 * D + j'.1) = (N + i'.1) * D + j'.1 by ring,
          Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt j'.isLt, add_zero]
      have hmod : (N * D + (i'.1 * D + j'.1)) % D = j'.1 := by
        rw [show N * D + (i'.1 * D + j'.1) = (N + i'.1) * D + j'.1 by ring,
          Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j'.isLt]
      have hnot_c : ¬ (⟨D + 2 + N * D + (i'.1 * D + j'.1),
          by have : (N + D) * D = N * D + D * D := Nat.add_mul N D D; omega⟩ :
          Fin (D + 2 + (N + D) * D)).1 < D + 2 := by dsimp; omega
      have hlast : lastRow.1 + 1 = N + D := by dsimp [lastRow]; omega
      rw [h1, nsPackedState, Matrix.of_apply, dite_eq_right hnot_c]
      have hlt_nd : (D + 2 + N * D + (i'.1 * D + j'.1) - (D + 2)) / D < N + D := by
        rw [show D + 2 + N * D + (i'.1 * D + j'.1) - (D + 2) =
          N * D + (i'.1 * D + j'.1) by omega, hdiv]; exact Nat.add_lt_add_left i'.isLt N
      rw [dite_eq_left ⟨hlast, hlt_nd⟩]
      simp [show D + 2 + N * D + (i'.1 * D + j'.1) - (D + 2) =
        N * D + (i'.1 * D + j'.1) by omega, hdiv, hmod, show ¬ N + i'.1 < N by omega, j'.isLt]
    · have hbd : k'.1 * D + i'.1 < N * D := by
        have : (k'.1 + 1) * D ≤ N * D := Nat.mul_le_mul_right D k'.isLt
        rw [Nat.add_one_mul] at this; omega
      have h1 := linearPrim_row_unit_val (nsCompactH N D)
        (nsPackedState hD A b M₀ (N + D) le_rfl) lastRow
        ⟨1 + D * D + k'.1 * D + i'.1, by omega⟩
        ⟨D + 2 + (k'.1 * D + i'.1), by
          have : (N + D) * D = N * D + D * D := Nat.add_mul N D D; omega⟩
        fun r ↦ by
          dsimp only [nsCompactH]; rw [Matrix.of_apply]
          rw [ite_eq_right (by omega : 1 + D * D + k'.1 * D + i'.1 ≠ 0),
            ite_eq_right (by omega : ¬ 1 + D * D + k'.1 * D + i'.1 < 1 + D * D),
            show 1 + D * D + k'.1 * D + i'.1 - (1 + D * D) = k'.1 * D + i'.1 by omega]
      have hdiv : (k'.1 * D + i'.1) / D = k'.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt i'.isLt, add_zero]
      have hmod : (k'.1 * D + i'.1) % D = i'.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.isLt]
      have hnot_c : ¬ (⟨D + 2 + (k'.1 * D + i'.1),
          by have : (N + D) * D = N * D + D * D := Nat.add_mul N D D; omega⟩ :
          Fin (D + 2 + (N + D) * D)).1 < D + 2 := by dsimp; omega
      have hlast : lastRow.1 + 1 = N + D := by dsimp [lastRow]; omega
      have hlt_nd : (D + 2 + (k'.1 * D + i'.1) - (D + 2)) / D < N + D := by
        rw [show D + 2 + (k'.1 * D + i'.1) - (D + 2) = k'.1 * D + i'.1 by omega, hdiv]
        exact Nat.lt_of_lt_of_le k'.isLt (Nat.le_add_right N D)
      rw [h1, nsPackedState, Matrix.of_apply, dite_eq_right hnot_c, dite_eq_left ⟨hlast, hlt_nd⟩]
      simp [show D + 2 + (k'.1 * D + i'.1) - (D + 2) = k'.1 * D + i'.1 by omega, hdiv, hmod,
        k'.isLt, i'.isLt]
  dsimp only [nsStepPrimProg]
  rw [PrimProg.eval_linear, PrimProg.eval_comp, nsGatherRows_eval hD A b M₀ (N + D) le_rfl,
    PrimProg.eval_linear, PrimProg.eval_comp, PrimProg.eval_comp, PrimProg.eval_comp,
    PrimProg.eval_linear, PrimProg.eval_nil]
  have hG := nsGramProg_row hD A M₀ lastRow _ hComp
  have hQ := nsMatMulProg_row hD M₀ (Aᵀ * A) false lastRow _ hG
  have hR := nsMatMulProg_row hD M₀ (if false then M₀ * (Aᵀ * A) else (Aᵀ * A) * M₀) true
    lastRow _ hQ
  simp only [Bool.false_eq_true, ↓reduceIte] at hR
  rw [linearPrim_apply, Matrix.mul_apply]
  have hij : i.1 * D + j.1 < D * D := by
    have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
    rw [Nat.add_one_mul] at this; omega
  set v := (nsMatMulProg N D true).eval
    ((nsMatMulProg N D false).eval
      ((nsGramProg N D).eval
        (linearPrim (nsCompactH N D) (nsPackedState hD A b M₀ (N + D) le_rfl)))) lastRow
  have hsplit : ∀ r : Fin (1 + D * D + D * D),
      v r * nsFinalH D r ⟨i.1 * D + j.1, hij⟩ =
        2 * (v r * if r.1 = 1 + (i.1 * D + j.1) then 1 else 0) -
          (v r * if r.1 = 1 + D * D + (i.1 * D + j.1) then 1 else 0) := fun r ↦ by
    dsimp only [nsFinalH]; rw [Matrix.of_apply]; dsimp only; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hM : (∑ r : Fin (1 + D * D + D * D),
      v r * if r.1 = 1 + (i.1 * D + j.1) then (1 : ℝ) else 0) = M₀ i j := by
    rw [Finset.sum_eq_single ⟨1 + (i.1 * D + j.1), by omega⟩]
    · simp only [↓reduceIte, mul_one]; simpa [add_assoc] using hR.2.1 i j
    · intro r _ hr; simp [show r.1 ≠ 1 + (i.1 * D + j.1) from fun h ↦ hr (Fin.ext h)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hP : (∑ r : Fin (1 + D * D + D * D),
      v r * if r.1 = 1 + D * D + (i.1 * D + j.1) then (1 : ℝ) else 0) =
      (M₀ * ((Aᵀ * A) * M₀)) i j := by
    rw [Finset.sum_eq_single ⟨1 + D * D + (i.1 * D + j.1), by omega⟩]
    · simp only [↓reduceIte, mul_one]; simpa [add_assoc] using hR.2.2 i j
    · intro r _ hr; simp [show r.1 ≠ 1 + D * D + (i.1 * D + j.1) from fun h ↦ hr (Fin.ext h)]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hM, hP, newtonSchulzStep_def, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

/-- Compiled `FullBaseConvLayer` sequence implementing `newtonSchulzStep` directly from the
unaugmented input `nsPrimInput A b M₀` (`app:primitives_newtons`) when `1 ≤ D`. -/
def nsStepFullBCProg (N D : ℕ) (hD : 1 ≤ D) : FullBCProg (N + D) (D + 1) (D * D) :=
  .causalOut (nsPromptLiftLayer N D) (nsStepPrimProg N D hD).toFullBCProg

/-- Evaluating `nsStepFullBCProg` on `nsPrimInput A b M₀` produces `flatten(newtonSchulzStep A M₀)`
in the final row `N + D - 1`. -/
theorem newtonSchulzStep_eq_fullBaseConv {N D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin N) (Fin D) ℝ)
    (b : Fin N → ℝ) (M₀ : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    (nsStepFullBCProg N D hD).eval (nsPrimInput A b M₀) ⟨N + D - 1, by omega⟩
        ⟨i.1 * D + j.1, by
          have : (i.1 + 1) * D ≤ D * D := Nat.mul_le_mul_right D i.isLt
          rw [Nat.add_one_mul] at this; omega⟩ = newtonSchulzStep A M₀ i j := by
  dsimp only [nsStepFullBCProg]
  rw [FullBCProg.eval_causalOut, nsPromptLiftLayer_evalCausal, PrimProg.toFullBCProg_eval,
    newtonSchulzStep_eq_primComp]

end Papers.arxiv_2503_12295
