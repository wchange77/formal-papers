module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.CounterMachine

import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Undecidability of Two-Counter Machine Halting via Universal `TM0`

This module completes the unconditional proof (under standard Lean axioms) of undecidability of
the two-counter machine halting problem (`not_computablePred_twoCounterHalts`, Appendix B,
`main.tex:1148-1149`) by compiling any finite Post–Turing machine `Turing.TM0.Machine Γ Λ` into a
`ThreeCounterMachine` (encoding the left and right `ListBlank` tape halves in base
`B = max 2 |Γ|`), composing with `compile3to2` (`CounterMachine.lean`), and prepending a
primitive-recursive initialization prefix for `Turing.TM0.Universal.M₀'` (`CslibFrontier`) to
reduce `ComputablePred.halting_problem 0` (`Mathlib.Computability.Halting`).

## Main results
- `Papers.arxiv_1910_09072.not_computablePred_twoCounterHalts`: undecidability of the halting
  problem for two-counter machines (`main.tex:1148-1149`).
-/

namespace Papers.arxiv_1910_09072

open Turing StateTransition

public section

/-! ### Stage 1: Finite `TM0` Compiled to `ThreeCounterMachine` -/

section TM0To3CM

private def baseB (Γ : Type) [Fintype Γ] : ℕ :=
  max 2 (Fintype.card Γ)

variable {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [Inhabited Γ] [Inhabited Λ]

private noncomputable def symToFin : Γ → Fin (baseB Γ) :=
  let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  let hpos : 0 < Fintype.card Γ := Fintype.card_pos
  let sw : Equiv.Perm (Fin (Fintype.card Γ)) := Equiv.swap (e default) ⟨0, hpos⟩
  fun g => ⟨(sw (e g)).val, lt_of_lt_of_le (sw (e g)).isLt (le_max_right _ _)⟩

private noncomputable def finToSym (k : Fin (baseB Γ)) : Γ :=
  let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  let hpos : 0 < Fintype.card Γ := Fintype.card_pos
  let sw : Equiv.Perm (Fin (Fintype.card Γ)) := Equiv.swap (e default) ⟨0, hpos⟩
  if hk : k.val < Fintype.card Γ then e.symm (sw ⟨k.val, hk⟩) else default

private theorem symToFin_default : (symToFin (Γ := Γ) default).val = 0 := by
  simp [symToFin]

private theorem finToSym_symToFin (g : Γ) : finToSym (symToFin g) = g := by
  simp only [finToSym, symToFin, Fin.isLt, ↓reduceDIte, Fin.eta]
  have h1 : (Equiv.swap ((Fintype.equivFin Γ) default) ⟨0, Fintype.card_pos⟩)
      ((Equiv.swap ((Fintype.equivFin Γ) default) ⟨0, Fintype.card_pos⟩)
        ((Fintype.equivFin Γ) g)) = (Fintype.equivFin Γ) g :=
    Equiv.swap_apply_self _ _ _
  rw [h1, Equiv.symm_apply_apply]

private noncomputable def encSymList (l : List Γ) : ℕ :=
  l.foldr (fun g acc => (symToFin g).val + baseB Γ * acc) 0

private theorem encSymList_append (l₁ l₂ : List Γ) :
    encSymList (l₁ ++ l₂) = encSymList l₁ + baseB Γ ^ l₁.length * encSymList l₂ := by
  induction l₁ with
  | nil => simp [encSymList]
  | cons a rest ih =>
    simp only [List.cons_append, encSymList, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ']
    ring

private theorem encSymList_replicate_default (k : ℕ) :
    encSymList (List.replicate k (default : Γ)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, encSymList, List.foldr_cons] at ih ⊢
    rw [symToFin_default, ih]; simp

private noncomputable def encListBlank (lb : ListBlank Γ) : ℕ :=
  lb.liftOn encSymList fun a b hab => by
    obtain ⟨k, rfl⟩ := hab
    rw [encSymList_append, encSymList_replicate_default, mul_zero, add_zero]

private theorem encListBlank_mk (l : List Γ) : encListBlank (ListBlank.mk l) = encSymList l := rfl

private theorem encListBlank_cons (a : Γ) (lb : ListBlank Γ) :
    encListBlank (lb.cons a) = (symToFin a).val + baseB Γ * encListBlank lb := by
  induction lb using ListBlank.induction_on with | _ l =>
    rw [ListBlank.cons_mk, encListBlank_mk, encListBlank_mk]
    rfl

private theorem encListBlank_mod (lb : ListBlank Γ) :
    encListBlank lb % baseB Γ = (symToFin lb.head).val := by
  induction lb using ListBlank.induction_on with | _ l =>
    cases l with
    | nil =>
      rw [ListBlank.head_mk, encListBlank_mk]
      simp [encSymList, symToFin_default]
    | cons a rest =>
      rw [ListBlank.head_mk, encListBlank_mk]
      simp only [List.headI_cons, encSymList, List.foldr_cons]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (symToFin a).isLt]

private theorem encListBlank_div (lb : ListBlank Γ) :
    encListBlank lb / baseB Γ = encListBlank lb.tail := by
  induction lb using ListBlank.induction_on with | _ l =>
    cases l with
    | nil =>
      rw [ListBlank.tail_mk, encListBlank_mk, encListBlank_mk]
      simp [encSymList]
    | cons a rest =>
      rw [ListBlank.tail_mk, encListBlank_mk, encListBlank_mk]
      simp only [List.tail_cons, encSymList, List.foldr_cons]
      have hB : 0 < baseB Γ := lt_of_lt_of_le (by omega) (le_max_left 2 _)
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (symToFin a).isLt, Nat.zero_add]

private def tmStride (B : ℕ) : ℕ := 7 * B + 6

private def padTM3 (B : ℕ) (l : List ThreeCounterInstr) : List ThreeCounterInstr :=
  l ++ List.replicate (tmStride B - l.length) (.inc .r₂ 0)

private def pushBlock3 (base B v nextPC : ℕ) (r : Counter3) : List ThreeCounterInstr :=
  [.zeroTest r (base + 1) (base + B + 2 + (B - v)), .dec r (base + 2)] ++
  ((List.range B).map fun j => .inc .r₂ (if j + 1 < B then base + 2 + j + 1 else base)) ++
  ((List.range B).map fun j => .inc .r₂ (base + B + 2 + j + 1)) ++
  [.zeroTest .r₂ (base + 2 * B + 3) nextPC,
   .dec .r₂ (base + 2 * B + 4),
   .inc r (base + 2 * B + 2)]

private def popBlock3 (P B : ℕ) (r : Counter3) (targetOf : ℕ → ℕ) : List ThreeCounterInstr :=
  ((List.range B).flatMap fun j =>
    [.zeroTest r (P + 2 * j + 1) (P + 2 * B + 1 + 3 * j), .dec r (P + 2 * j + 2)]) ++
  [.inc .r₂ P] ++
  ((List.range B).flatMap fun rem =>
    [.zeroTest .r₂ (P + 2 * B + 1 + 3 * rem + 1) (targetOf rem),
     .dec .r₂ (P + 2 * B + 1 + 3 * rem + 2),
     .inc r (P + 2 * B + 1 + 3 * rem)])

private theorem pushBlock3_length (base B v nextPC : ℕ) (r : Counter3) :
    (pushBlock3 base B v nextPC r).length = 2 * B + 5 := by
  simp only [pushBlock3, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range]
  omega

private theorem popBlock3_length (P B : ℕ) (r : Counter3) (targetOf : ℕ → ℕ) :
    (popBlock3 P B r targetOf).length = 5 * B + 1 := by
  unfold popBlock3
  rw [List.length_append, List.length_append,
    length_flatMap_const_len _ _ 2 (fun _ _ => rfl),
    length_flatMap_const_len _ _ 3 (fun _ _ => rfl)]
  simp; omega

private noncomputable def compileTM0Block (M : TM0.Machine Γ Λ) (idx : ℕ) :
    List ThreeCounterInstr :=
  let B := baseB Γ
  let Q := Fintype.card Λ
  let S := tmStride B
  let base := idx * S
  let haltPC := Q * B * S
  let eΛ := Fintype.equivFin Λ
  let qIdx := idx / B
  let aIdx := idx % B
  if hq : qIdx < Q then
    let q := eΛ.symm ⟨qIdx, hq⟩
    let a := finToSym (Γ := Γ) ⟨aIdx, Nat.mod_lt idx (lt_of_lt_of_le (by omega) (le_max_left 2 _))⟩
    match M q a with
    | none => padTM3 B [.zeroTest .r₂ haltPC haltPC]
    | some (q', .write b) =>
        let dst := ((eΛ q').val * B + (symToFin b).val) * S
        padTM3 B [.zeroTest .r₂ dst dst]
    | some (q', .move .right) =>
        pushBlock3 base B aIdx (base + 2 * B + 5) .r₀ ++
        popBlock3 (base + 2 * B + 5) B .r₁ (fun rem => ((eΛ q').val * B + rem) * S)
    | some (q', .move .left) =>
        pushBlock3 base B aIdx (base + 2 * B + 5) .r₁ ++
        popBlock3 (base + 2 * B + 5) B .r₀ (fun rem => ((eΛ q').val * B + rem) * S)
  else
    padTM3 B []

private noncomputable def compileTM0To3CM (M : TM0.Machine Γ Λ) : ThreeCounterMachine :=
  ⟨(List.range (Fintype.card Λ * baseB Γ)).flatMap (compileTM0Block M)⟩

private theorem compileTM0Block_length (M : TM0.Machine Γ Λ) (idx : ℕ) :
    (compileTM0Block M idx).length = tmStride (baseB Γ) := by
  unfold compileTM0Block
  dsimp only
  split_ifs with hq
  · split
    · simp [padTM3, tmStride]
    · simp [padTM3, tmStride]
    · rw [List.length_append, pushBlock3_length, popBlock3_length]; simp [tmStride]; omega
    · rw [List.length_append, pushBlock3_length, popBlock3_length]; simp [tmStride]; omega
  · simp [padTM3]

private noncomputable def encTM0Cfg3 (cfg : TM0.Cfg Γ Λ) : ℕ × ℕ × ℕ × ℕ :=
  let B := baseB Γ
  let S := tmStride B
  (((Fintype.equivFin Λ cfg.q).val * B + (symToFin cfg.Tape.head).val) * S,
    encListBlank cfg.Tape.left, encListBlank cfg.Tape.right, 0)

/-- Pair-register helper avoiding code duplication between `.r₀` and `.r₁` push/pop blocks. -/
private def mk3 (r : Counter3) (pc x y r₂ : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match r with
  | .r₀ => (pc, x, y, r₂)
  | .r₁ => (pc, y, x, r₂)
  | .r₂ => (pc, x, y, r₂)

private theorem run_pushBlock3 (M3 : ThreeCounterMachine) (base B v nextPC : ℕ) (r : Counter3)
    (hr : r = .r₀ ∨ r = .r₁) (hB : 2 ≤ B) (hv : v < B)
    (hfetch : ∀ off < 2 * B + 5,
      M3.body[base + off]? = (pushBlock3 base B v nextPC r)[off]?)
    (x y : ℕ) :
    ∃ k > 0, stepN M3.step k (mk3 r base x y 0) = some (mk3 r nextPC (B * x + v) y 0) := by
  have h0 : M3.body[base]? = some (.zeroTest r (base + 1) (base + B + 2 + (B - v))) := by
    have := hfetch 0 (by omega); simpa [pushBlock3] using this
  have h1 : M3.body[base + 1]? = some (.dec r (base + 2)) := by
    have := hfetch 1 (by omega); simpa [pushBlock3] using this
  have hmul_inc : ∀ j < B,
      M3.body[base + 2 + j]? = some (.inc .r₂ (if j + 1 < B then base + 2 + j + 1 else base)) := by
    intro j hj
    have := hfetch (2 + j) (by omega)
    rw [show base + (2 + j) = base + 2 + j by omega] at this
    rw [this]; unfold pushBlock3
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_range hj, Option.map_some]
  have hadd_inc : ∀ j < B,
      M3.body[base + B + 2 + j]? = some (.inc .r₂ (base + B + 2 + j + 1)) := by
    intro j hj
    have := hfetch (B + 2 + j) (by omega)
    rw [show base + (B + 2 + j) = base + B + 2 + j by omega] at this
    rw [this]; unfold pushBlock3
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, show B + 2 + j - (0 + 1 + 1 + B) = j by omega, List.getElem?_map,
      List.getElem?_range hj, Option.map_some]
  have hb0 : M3.body[base + 2 * B + 2]? = some (.zeroTest .r₂ (base + 2 * B + 3) nextPC) := by
    have := hfetch (2 * B + 2) (by omega)
    rw [show base + (2 * B + 2) = base + 2 * B + 2 by omega] at this
    rw [this]; unfold pushBlock3
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, show 2 * B + 2 - (0 + 1 + 1 + B + B) = 0 by omega]
    rfl
  have hb1 : M3.body[base + 2 * B + 3]? = some (.dec .r₂ (base + 2 * B + 4)) := by
    have := hfetch (2 * B + 3) (by omega)
    rw [show base + (2 * B + 3) = base + 2 * B + 3 by omega] at this
    rw [this]; unfold pushBlock3
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, show 2 * B + 3 - (0 + 1 + 1 + B + B) = 1 by omega]
    rfl
  have hb2 : M3.body[base + 2 * B + 4]? = some (.inc r (base + 2 * B + 2)) := by
    have := hfetch (2 * B + 4) (by omega)
    rw [show base + (2 * B + 4) = base + 2 * B + 4 by omega] at this
    rw [this]; unfold pushBlock3
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, show 2 * B + 4 - (0 + 1 + 1 + B + B) = 2 by omega]
    rfl
  have hstep_zt_r : ∀ pc k m c r₂, M3.body[pc]? = some (.zeroTest r k m) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r (if c > 0 then k else m) c y r₂) := by
    intro pc k m c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_dec_r : ∀ pc k c r₂, M3.body[pc]? = some (.dec r k) →
      M3.step (mk3 r pc (c + 1) y r₂) = some (mk3 r k c y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_inc_r : ∀ pc k c r₂, M3.body[pc]? = some (.inc r k) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r k (c + 1) y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_inc2 : ∀ pc k c r₂, M3.body[pc]? = some (.inc .r₂ k) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r k c y (r₂ + 1)) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_zt2 : ∀ pc k m c r₂, M3.body[pc]? = some (.zeroTest .r₂ k m) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r (if r₂ > 0 then k else m) c y r₂) := by
    intro pc k m c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_dec2 : ∀ pc k c r₂, M3.body[pc]? = some (.dec .r₂ k) →
      M3.step (mk3 r pc c y (r₂ + 1)) = some (mk3 r k c y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hchainB : ∀ c r₂,
      stepN M3.step B (mk3 r (base + 2) c y r₂) = some (mk3 r base c y (r₂ + B)) := by
    suffices h : ∀ k ≤ B, 0 < k → ∀ c r₂,
        stepN M3.step k (mk3 r (base + 2 + (B - k)) c y r₂) = some (mk3 r base c y (r₂ + k)) by
      intro c r₂; simpa using h B le_rfl (by omega) c r₂
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _ c r₂
      rw [stepN_succ, hstep_inc2 _ _ c r₂ (hmul_inc (B - (k + 1)) (by omega)), Option.bind_some]
      cases k with
      | zero => simp [show ¬ (B - 1 + 1 < B) by omega, stepN_zero]
      | succ k' =>
        have hlt : B - (k' + 2) + 1 < B := by omega
        simp only [hlt, ↓reduceIte,
          show base + 2 + (B - (k' + 2)) + 1 = base + 2 + (B - (k' + 1)) by omega]
        rw [ih (by omega) (by omega) c (r₂ + 1), show r₂ + 1 + (k' + 1) = r₂ + (k' + 2) by omega]
  have hmul : ∀ c r₂, stepN M3.step ((B + 2) * c + 1) (mk3 r base c y r₂) =
      some (mk3 r (base + B + 2 + (B - v)) 0 y (r₂ + B * c)) := by
    intro c
    induction c with
    | zero =>
      intro r₂
      rw [Nat.mul_zero, Nat.zero_add, stepN_one, hstep_zt_r _ _ _ 0 r₂ h0]
      simp
    | succ c ih =>
      intro r₂
      have hs0 : stepN M3.step 1 (mk3 r base (c + 1) y r₂) =
          some (mk3 r (base + 1) (c + 1) y r₂) := by
        rw [stepN_one, hstep_zt_r _ _ _ (c + 1) r₂ h0]; simp
      have hs1 : stepN M3.step 1 (mk3 r (base + 1) (c + 1) y r₂) =
          some (mk3 r (base + 2) c y r₂) := by
        rw [stepN_one, hstep_dec_r _ _ c r₂ h1]
      have hlp := stepN_trans (stepN_trans hs0 hs1) (hchainB c r₂)
      rw [show (B + 2) * (c + 1) + 1 = (1 + 1 + B) + ((B + 2) * c + 1) by ring]
      rw [stepN_trans hlp (ih (r₂ + B)), show r₂ + B + B * c = r₂ + B * (c + 1) by ring]
  have haddv : ∀ k ≤ B, ∀ r₂,
      stepN M3.step k (mk3 r (base + B + 2 + (B - k)) 0 y r₂) =
        some (mk3 r (base + 2 * B + 2) 0 y (r₂ + k)) := by
    intro k
    induction k with
    | zero =>
      intro _ r₂
      rw [Nat.sub_zero, Nat.add_zero, show base + B + 2 + B = base + 2 * B + 2 by omega]
      rfl
    | succ k ih =>
      intro hk r₂
      rw [stepN_succ, hstep_inc2 _ _ 0 r₂ (hadd_inc (B - (k + 1)) (by omega)), Option.bind_some,
        show base + B + 2 + (B - (k + 1)) + 1 = base + B + 2 + (B - k) by omega,
        ih (by omega) (r₂ + 1), show r₂ + 1 + k = r₂ + (k + 1) by omega]
  have hcopy : ∀ c r₂, stepN M3.step (3 * r₂ + 1) (mk3 r (base + 2 * B + 2) c y r₂) =
      some (mk3 r nextPC (c + r₂) y 0) := by
    intro c r₂
    induction r₂ generalizing c with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, stepN_one, hstep_zt2 _ _ _ c 0 hb0]; simp
    | succ r₂ ih =>
      have hs0 : stepN M3.step 1 (mk3 r (base + 2 * B + 2) c y (r₂ + 1)) =
          some (mk3 r (base + 2 * B + 3) c y (r₂ + 1)) := by
        rw [stepN_one, hstep_zt2 _ _ _ c (r₂ + 1) hb0]; simp
      have hs1 : stepN M3.step 1 (mk3 r (base + 2 * B + 3) c y (r₂ + 1)) =
          some (mk3 r (base + 2 * B + 4) c y r₂) := by
        rw [stepN_one, hstep_dec2 _ _ c r₂ hb1]
      have hs2 : stepN M3.step 1 (mk3 r (base + 2 * B + 4) c y r₂) =
          some (mk3 r (base + 2 * B + 2) (c + 1) y r₂) := by
        rw [stepN_one, hstep_inc_r _ _ c r₂ hb2]
      have h3 := stepN_trans (stepN_trans hs0 hs1) hs2
      rw [show 3 * (r₂ + 1) + 1 = (1 + 1 + 1) + (3 * r₂ + 1) by omega,
        stepN_trans h3 (ih (c + 1)), show c + 1 + r₂ = c + (r₂ + 1) by omega]
  have hA := hmul x 0
  rw [Nat.zero_add] at hA
  have hB' := haddv v (by omega) (B * x)
  have hC := hcopy 0 (B * x + v)
  rw [Nat.zero_add] at hC
  exact ⟨((B + 2) * x + 1) + v + (3 * (B * x + v) + 1), by omega,
    stepN_trans (stepN_trans hA hB') hC⟩

private theorem run_popBlock3 (M3 : ThreeCounterMachine) (P B : ℕ) (r : Counter3)
    (hr : r = .r₀ ∨ r = .r₁) (targetOf : ℕ → ℕ) (hB : 2 ≤ B)
    (hfetch : ∀ off < 5 * B + 1, M3.body[P + off]? = (popBlock3 P B r targetOf)[off]?)
    (x y : ℕ) :
    ∃ k > 0, stepN M3.step k (mk3 r P x y 0) = some (mk3 r (targetOf (x % B)) (x / B) y 0) := by
  let part1 : List ThreeCounterInstr := (List.range B).flatMap fun j =>
    [.zeroTest r (P + 2 * j + 1) (P + 2 * B + 1 + 3 * j), .dec r (P + 2 * j + 2)]
  let part2 : List ThreeCounterInstr := (List.range B).flatMap fun rem =>
    [.zeroTest .r₂ (P + 2 * B + 1 + 3 * rem + 1) (targetOf rem),
     .dec .r₂ (P + 2 * B + 1 + 3 * rem + 2),
     .inc r (P + 2 * B + 1 + 3 * rem)]
  have hp1 : part1.length = 2 * B := by
    rw [length_flatMap_const_len _ _ 2 (fun _ _ => rfl), List.length_range]; omega
  have hp2 : part2.length = 3 * B := by
    rw [length_flatMap_const_len _ _ 3 (fun _ _ => rfl), List.length_range]; omega
  have hpop_eq : popBlock3 P B r targetOf = part1 ++ [.inc .r₂ P] ++ part2 := rfl
  have hz : ∀ j < B,
      M3.body[P + 2 * j]? = some (.zeroTest r (P + 2 * j + 1) (P + 2 * B + 1 + 3 * j)) := by
    intro j hj
    rw [hfetch (2 * j) (by omega), hpop_eq,
      List.getElem?_append_left (by simp only [List.length_append, hp1]; omega),
      List.getElem?_append_left (by omega)]
    have hget := getElem?_flatMap_const_len (List.range B) (fun j =>
      [ThreeCounterInstr.zeroTest r (P + 2 * j + 1) (P + 2 * B + 1 + 3 * j),
        .dec r (P + 2 * j + 2)]) 2 (fun _ _ => rfl) j 0 (by simpa using hj) (by omega)
    have hidx : 2 * j = j * 2 + 0 := by omega
    conv_lhs => rw [hidx]
    rw [hget, List.getElem_range]; rfl
  have hd : ∀ j < B, M3.body[P + 2 * j + 1]? = some (.dec r (P + 2 * j + 2)) := by
    intro j hj
    have := hfetch (2 * j + 1) (by omega)
    rw [show P + (2 * j + 1) = P + 2 * j + 1 by omega] at this
    rw [this, hpop_eq,
      List.getElem?_append_left (by simp only [List.length_append, hp1]; omega),
      List.getElem?_append_left (by omega)]
    have hget := getElem?_flatMap_const_len (List.range B) (fun j =>
      [ThreeCounterInstr.zeroTest r (P + 2 * j + 1) (P + 2 * B + 1 + 3 * j),
        .dec r (P + 2 * j + 2)]) 2 (fun _ _ => rfl) j 1 (by simpa using hj) (by omega)
    have hidx : 2 * j + 1 = j * 2 + 1 := by omega
    conv_lhs => rw [hidx]
    rw [hget, List.getElem_range]; rfl
  have hinc : M3.body[P + 2 * B]? = some (.inc .r₂ P) := by
    have hlen : (part1 ++ [ThreeCounterInstr.inc .r₂ P]).length = 2 * B + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hp1]
    rw [hfetch (2 * B) (by omega), hpop_eq,
      List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega), hp1, Nat.sub_self]
    rfl
  have hcp_get : ∀ rem < B, ∀ off < 3,
      M3.body[P + 2 * B + 1 + 3 * rem + off]? =
        ([ThreeCounterInstr.zeroTest .r₂ (P + 2 * B + 1 + 3 * rem + 1) (targetOf rem),
          .dec .r₂ (P + 2 * B + 1 + 3 * rem + 2),
          .inc r (P + 2 * B + 1 + 3 * rem)])[off]? := by
    intro rem hrem off hoff
    have hlen : (part1 ++ [ThreeCounterInstr.inc .r₂ P]).length = 2 * B + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hp1]
    have := hfetch (2 * B + 1 + 3 * rem + off) (by omega)
    rw [show P + (2 * B + 1 + 3 * rem + off) = P + 2 * B + 1 + 3 * rem + off by omega] at this
    rw [this, hpop_eq, List.getElem?_append_right (by omega), hlen]
    have hsub : 2 * B + 1 + 3 * rem + off - (2 * B + 1) = rem * 3 + off := by omega
    rw [hsub]
    have hget := getElem?_flatMap_const_len (List.range B) (fun rem =>
      [ThreeCounterInstr.zeroTest .r₂ (P + 2 * B + 1 + 3 * rem + 1) (targetOf rem),
        .dec .r₂ (P + 2 * B + 1 + 3 * rem + 2),
        .inc r (P + 2 * B + 1 + 3 * rem)]) 3 (fun _ _ => rfl) rem off
      (by simpa using hrem) hoff
    rw [hget, List.getElem_range]
  have hstep_zt_r : ∀ pc k m c r₂, M3.body[pc]? = some (.zeroTest r k m) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r (if c > 0 then k else m) c y r₂) := by
    intro pc k m c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_dec_r : ∀ pc k c r₂, M3.body[pc]? = some (.dec r k) →
      M3.step (mk3 r pc (c + 1) y r₂) = some (mk3 r k c y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_inc_r : ∀ pc k c r₂, M3.body[pc]? = some (.inc r k) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r k (c + 1) y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_inc2 : ∀ pc k c r₂, M3.body[pc]? = some (.inc .r₂ k) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r k c y (r₂ + 1)) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_zt2 : ∀ pc k m c r₂, M3.body[pc]? = some (.zeroTest .r₂ k m) →
      M3.step (mk3 r pc c y r₂) = some (mk3 r (if r₂ > 0 then k else m) c y r₂) := by
    intro pc k m c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hstep_dec2 : ∀ pc k c r₂, M3.body[pc]? = some (.dec .r₂ k) →
      M3.step (mk3 r pc c y (r₂ + 1)) = some (mk3 r k c y r₂) := by
    intro pc k c r₂ h
    rcases hr with rfl | rfl <;> simp [mk3, ThreeCounterMachine.step_eq_match, h]
  have hpass : ∀ k ≤ B, ∀ c r₂,
      stepN M3.step (2 * k) (mk3 r P (c + k) y r₂) = some (mk3 r (P + 2 * k) c y r₂) := by
    intro k
    induction k with
    | zero => intro _ c r₂; simp [stepN_zero]
    | succ k ih =>
      intro hk c r₂
      have h1 := ih (by omega) (c + 1) r₂
      rw [show c + 1 + k = c + (k + 1) by omega] at h1
      have hs0 : stepN M3.step 1 (mk3 r (P + 2 * k) (c + 1) y r₂) =
          some (mk3 r (P + 2 * k + 1) (c + 1) y r₂) := by
        rw [stepN_one, hstep_zt_r _ _ _ (c + 1) r₂ (hz k (by omega))]; simp
      have hs1 : stepN M3.step 1 (mk3 r (P + 2 * k + 1) (c + 1) y r₂) =
          some (mk3 r (P + 2 * (k + 1)) c y r₂) := by
        rw [stepN_one, hstep_dec_r _ _ c r₂ (hd k (by omega)),
          show P + 2 * k + 2 = P + 2 * (k + 1) by omega]
      rw [show 2 * (k + 1) = 2 * k + (1 + 1) by omega]
      exact stepN_trans h1 (stepN_trans hs0 hs1)
  have hdiv : ∀ q rem r₂, rem < B →
      stepN M3.step ((2 * B + 1) * q) (mk3 r P (B * q + rem) y r₂) =
        some (mk3 r P rem y (r₂ + q)) := by
    intro q
    induction q with
    | zero => intro rem r₂ _; simp [stepN_zero]
    | succ q ih =>
      intro rem r₂ hrem
      have h1 := hpass B le_rfl (B * q + rem) r₂
      rw [show B * q + rem + B = B * (q + 1) + rem by ring] at h1
      have h2 : stepN M3.step 1 (mk3 r (P + 2 * B) (B * q + rem) y r₂) =
          some (mk3 r P (B * q + rem) y (r₂ + 1)) := by
        rw [stepN_one, hstep_inc2 _ _ (B * q + rem) r₂ hinc]
      rw [show (2 * B + 1) * (q + 1) = (2 * B + 1) + (2 * B + 1) * q by ring]
      rw [stepN_trans (stepN_trans h1 h2) (ih rem (r₂ + 1) hrem),
        show r₂ + 1 + q = r₂ + (q + 1) by omega]
  have hcopy : ∀ rem < B, ∀ c r₂,
      stepN M3.step (3 * r₂ + 1) (mk3 r (P + 2 * B + 1 + 3 * rem) c y r₂) =
        some (mk3 r (targetOf rem) (c + r₂) y 0) := by
    intro rem hrem c r₂
    induction r₂ generalizing c with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, stepN_one,
        hstep_zt2 _ _ _ c 0 (by simpa using hcp_get rem hrem 0 (by omega))]; simp
    | succ r₂ ih =>
      have hs0 : stepN M3.step 1 (mk3 r (P + 2 * B + 1 + 3 * rem) c y (r₂ + 1)) =
          some (mk3 r (P + 2 * B + 1 + 3 * rem + 1) c y (r₂ + 1)) := by
        rw [stepN_one, hstep_zt2 _ _ _ c (r₂ + 1) (by simpa using hcp_get rem hrem 0 (by omega))]
        simp
      have hs1 : stepN M3.step 1 (mk3 r (P + 2 * B + 1 + 3 * rem + 1) c y (r₂ + 1)) =
          some (mk3 r (P + 2 * B + 1 + 3 * rem + 2) c y r₂) := by
        rw [stepN_one, hstep_dec2 _ _ c r₂ (hcp_get rem hrem 1 (by omega))]
      have hs2 : stepN M3.step 1 (mk3 r (P + 2 * B + 1 + 3 * rem + 2) c y r₂) =
          some (mk3 r (P + 2 * B + 1 + 3 * rem) (c + 1) y r₂) := by
        rw [stepN_one, hstep_inc_r _ _ c r₂ (hcp_get rem hrem 2 (by omega))]
      have h3 := stepN_trans (stepN_trans hs0 hs1) hs2
      rw [show 3 * (r₂ + 1) + 1 = (1 + 1 + 1) + (3 * r₂ + 1) by omega,
        stepN_trans h3 (ih (c + 1)), show c + 1 + r₂ = c + (r₂ + 1) by omega]
  let q := x / B
  let rem := x % B
  have hrem_lt : rem < B := Nat.mod_lt x (by omega)
  have h1 := hdiv q rem 0 hrem_lt
  rw [Nat.div_add_mod, Nat.zero_add] at h1
  have h2 := hpass rem (by omega) 0 q
  rw [Nat.zero_add] at h2
  have h3 : stepN M3.step 1 (mk3 r (P + 2 * rem) 0 y q) =
      some (mk3 r (P + 2 * B + 1 + 3 * rem) 0 y q) := by
    rw [stepN_one, hstep_zt_r _ _ _ 0 q (hz rem hrem_lt)]; simp
  have h4 := hcopy rem hrem_lt 0 q
  rw [Nat.zero_add] at h4
  exact ⟨(((2 * B + 1) * q + 2 * rem) + 1) + (3 * q + 1), by omega,
    stepN_trans (stepN_trans (stepN_trans h1 h2) h3) h4⟩

private theorem compileTM0To3CM_haltPC (M : TM0.Machine Γ Λ) :
    (compileTM0To3CM M).haltPC = Fintype.card Λ * baseB Γ * tmStride (baseB Γ) := by
  simp only [ThreeCounterMachine.haltPC_eq, compileTM0To3CM]
  rw [length_flatMap_const_len _ _ (tmStride (baseB Γ)) (fun _ _ => compileTM0Block_length M _),
    List.length_range]

private theorem compileTM0To3CM_sim (M : TM0.Machine Γ Λ) (cfg : TM0.Cfg Γ Λ) :
    match TM0.step M cfg with
    | some cfg' =>
        ∃ k > 0, stepN (compileTM0To3CM M).step k (encTM0Cfg3 cfg) = some (encTM0Cfg3 cfg')
    | none => ∃ k > 0, ∃ r₀ r₁ r₂,
        stepN (compileTM0To3CM M).step k (encTM0Cfg3 cfg) =
          some ((compileTM0To3CM M).haltPC, r₀, r₁, r₂) := by
  rcases cfg with ⟨q, ⟨a, L, R⟩⟩
  let B := baseB Γ
  let Q := Fintype.card Λ
  let S := tmStride B
  let eΛ := Fintype.equivFin Λ
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hBpos : 0 < B := by omega
  let idx := (eΛ q).val * B + (symToFin a).val
  have hidx_lt : idx < Q * B := by
    have hq := (eΛ q).isLt
    have ha := (symToFin a).isLt
    calc (eΛ q).val * B + (symToFin a).val
        < (eΛ q).val * B + B := Nat.add_lt_add_left ha _
      _ = ((eΛ q).val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ Q * B := Nat.mul_le_mul_right B hq
  have hdiv_idx : idx / B = (eΛ q).val := by
    simp only [idx]
    rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (symToFin a).isLt, Nat.add_zero]
  have hmod_idx : idx % B = (symToFin a).val := by
    simp only [idx]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (symToFin a).isLt]
  have hfetch : ∀ off < S,
      (compileTM0To3CM M).body[idx * S + off]? = (compileTM0Block M idx)[off]? := by
    intro off hoff
    unfold compileTM0To3CM
    have hget := getElem?_flatMap_const_len (List.range (Q * B)) (compileTM0Block M) S
      (fun _ _ => compileTM0Block_length M _) idx off (by simpa using hidx_lt) hoff
    rw [hget, List.getElem_range]
  have hblock_eq : compileTM0Block M idx =
      match M q a with
      | none => padTM3 B [.zeroTest .r₂ (Q * B * S) (Q * B * S)]
      | some (q', .write b) =>
          let dst := ((eΛ q').val * B + (symToFin b).val) * S
          padTM3 B [.zeroTest .r₂ dst dst]
      | some (q', .move .right) =>
          pushBlock3 (idx * S) B (symToFin a).val (idx * S + 2 * B + 5) .r₀ ++
          popBlock3 (idx * S + 2 * B + 5) B .r₁ (fun rem => ((eΛ q').val * B + rem) * S)
      | some (q', .move .left) =>
          pushBlock3 (idx * S) B (symToFin a).val (idx * S + 2 * B + 5) .r₁ ++
          popBlock3 (idx * S + 2 * B + 5) B .r₀ (fun rem => ((eΛ q').val * B + rem) * S) := by
    have hdiv' : idx / baseB Γ = (Fintype.equivFin Λ q).val := hdiv_idx
    have hmod' : idx % baseB Γ = (symToFin a).val := hmod_idx
    have hq_lt : idx / baseB Γ < Fintype.card Λ := by
      rw [hdiv']; exact (Fintype.equivFin Λ q).isLt
    have hq_eq : (Fintype.equivFin Λ).symm ⟨idx / baseB Γ, hq_lt⟩ = q := by
      have : (⟨idx / baseB Γ, hq_lt⟩ : Fin (Fintype.card Λ)) = Fintype.equivFin Λ q :=
        Fin.ext hdiv'
      rw [this, Equiv.symm_apply_apply]
    have ha_eq : finToSym (Γ := Γ) ⟨idx % baseB Γ,
        Nat.mod_lt idx (lt_of_lt_of_le (by omega) (le_max_left 2 _))⟩ = a := by
      have : (⟨idx % baseB Γ,
          Nat.mod_lt idx (lt_of_lt_of_le (by omega) (le_max_left 2 _))⟩ : Fin (baseB Γ)) =
          symToFin a := Fin.ext hmod'
      rw [this, finToSym_symToFin]
    unfold compileTM0Block
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hq_lt), hq_eq, ha_eq, hmod']
  simp only [TM0.step]
  cases hM : M q a with
  | none =>
    simp only [Option.map_none]
    have h0 : (compileTM0To3CM M).body[idx * S]? =
        some (.zeroTest .r₂ (compileTM0To3CM M).haltPC (compileTM0To3CM M).haltPC) := by
      have := hfetch 0 (by simp [S, tmStride])
      rw [Nat.add_zero, hblock_eq, hM] at this
      simpa [padTM3, compileTM0To3CM_haltPC, Q, B, S] using this
    refine ⟨1, by omega, encListBlank L, encListBlank R, 0, ?_⟩
    rw [stepN_one]
    simp [encTM0Cfg3, ThreeCounterMachine.step_eq_match, idx, B, S, eΛ, h0]
  | some p =>
    rcases p with ⟨q', stmt⟩
    simp only [Option.map_some]
    cases stmt with
    | write b =>
      let dst := ((eΛ q').val * B + (symToFin b).val) * S
      have h0 : (compileTM0To3CM M).body[idx * S]? = some (.zeroTest .r₂ dst dst) := by
        have := hfetch 0 (by simp [S, tmStride])
        rw [Nat.add_zero, hblock_eq, hM] at this
        simpa [padTM3, dst] using this
      refine ⟨1, by omega, ?_⟩
      rw [stepN_one]
      simp [encTM0Cfg3, Tape.write, ThreeCounterMachine.step_eq_match, idx, B, S, eΛ, h0, dst]
    | move d =>
      cases d with
      | right =>
        have hf1 : ∀ off < 2 * B + 5,
            (compileTM0To3CM M).body[idx * S + off]? =
              (pushBlock3 (idx * S) B (symToFin a).val (idx * S + 2 * B + 5) .r₀)[off]? := by
          intro off hoff
          rw [hfetch off (by simp [S, tmStride]; omega), hblock_eq, hM,
            List.getElem?_append_left (by rw [pushBlock3_length]; omega)]
        have hf2 : ∀ off < 5 * B + 1,
            (compileTM0To3CM M).body[(idx * S + 2 * B + 5) + off]? =
              (popBlock3 (idx * S + 2 * B + 5) B .r₁
                (fun rem => ((eΛ q').val * B + rem) * S))[off]? := by
          intro off hoff
          rw [show (idx * S + 2 * B + 5) + off = idx * S + (2 * B + 5 + off) by omega,
            hfetch _ (by simp [S, tmStride]; omega), hblock_eq, hM,
            List.getElem?_append_right (by rw [pushBlock3_length]; omega),
            pushBlock3_length, Nat.add_sub_cancel_left]
        obtain ⟨k₁, hk₁, h1⟩ := run_pushBlock3 (compileTM0To3CM M) (idx * S) B
          (symToFin a).val (idx * S + 2 * B + 5) .r₀ (Or.inl rfl) hB2 (symToFin a).isLt hf1
          (encListBlank L) (encListBlank R)
        obtain ⟨k₂, hk₂, h2⟩ := run_popBlock3 (compileTM0To3CM M) (idx * S + 2 * B + 5) B .r₁
          (Or.inr rfl) (fun rem => ((eΛ q').val * B + rem) * S) hB2 hf2
          (encListBlank R) (B * encListBlank L + (symToFin a).val)
        refine ⟨k₁ + k₂, by omega, ?_⟩
        have htot := stepN_trans h1 h2
        simpa only [mk3, encTM0Cfg3, Tape.move, encListBlank_cons, encListBlank_mod,
          encListBlank_div, add_comm, idx, B, S, eΛ] using htot
      | left =>
        have hf1 : ∀ off < 2 * B + 5,
            (compileTM0To3CM M).body[idx * S + off]? =
              (pushBlock3 (idx * S) B (symToFin a).val (idx * S + 2 * B + 5) .r₁)[off]? := by
          intro off hoff
          rw [hfetch off (by simp [S, tmStride]; omega), hblock_eq, hM,
            List.getElem?_append_left (by rw [pushBlock3_length]; omega)]
        have hf2 : ∀ off < 5 * B + 1,
            (compileTM0To3CM M).body[(idx * S + 2 * B + 5) + off]? =
              (popBlock3 (idx * S + 2 * B + 5) B .r₀
                (fun rem => ((eΛ q').val * B + rem) * S))[off]? := by
          intro off hoff
          rw [show (idx * S + 2 * B + 5) + off = idx * S + (2 * B + 5 + off) by omega,
            hfetch _ (by simp [S, tmStride]; omega), hblock_eq, hM,
            List.getElem?_append_right (by rw [pushBlock3_length]; omega),
            pushBlock3_length, Nat.add_sub_cancel_left]
        obtain ⟨k₁, hk₁, h1⟩ := run_pushBlock3 (compileTM0To3CM M) (idx * S) B
          (symToFin a).val (idx * S + 2 * B + 5) .r₁ (Or.inr rfl) hB2 (symToFin a).isLt hf1
          (encListBlank R) (encListBlank L)
        obtain ⟨k₂, hk₂, h2⟩ := run_popBlock3 (compileTM0To3CM M) (idx * S + 2 * B + 5) B .r₀
          (Or.inl rfl) (fun rem => ((eΛ q').val * B + rem) * S) hB2 hf2
          (encListBlank L) (B * encListBlank R + (symToFin a).val)
        refine ⟨k₁ + k₂, by omega, ?_⟩
        have htot := stepN_trans h1 h2
        simpa only [mk3, encTM0Cfg3, Tape.move, encListBlank_cons, encListBlank_mod,
          encListBlank_div, add_comm, idx, B, S, eΛ] using htot

end TM0To3CM

/-! ### Stage 3: Universal `TM0` Initialization Prefix and Undecidability -/

private def shiftInstr (d : ℕ) : TwoCounterInstr → TwoCounterInstr
  | .inc c k => .inc c (k + d)
  | .dec c k => .dec c (k + d)
  | .zeroTest c k m => .zeroTest c (k + d) (m + d)

private def mul3Block (base nextPC : ℕ) : List TwoCounterInstr :=
  [.zeroTest .c₁ (base + 1) (base + 5),
   .dec .c₁ (base + 2),
   .inc .c₂ (base + 3),
   .inc .c₂ (base + 4),
   .inc .c₂ base,
   .zeroTest .c₂ (base + 6) nextPC,
   .dec .c₂ (base + 7),
   .inc .c₁ (base + 5)]

private def initPrefix2CM (N₀ startPC : ℕ) : List TwoCounterInstr :=
  let prefLen := 2 + 8 * N₀
  [.inc .c₁ 1] ++
  ((List.range N₀).flatMap fun j => mul3Block (1 + 8 * j) (1 + 8 * (j + 1))) ++
  [.zeroTest .c₁ (startPC + prefLen) (startPC + prefLen)]

private def prependInit2CM (U : TwoCounterMachine) (N₀ startPC : ℕ) : TwoCounterMachine :=
  let prefLen := 2 + 8 * N₀
  ⟨initPrefix2CM N₀ startPC ++ U.body.map (shiftInstr prefLen)⟩

private theorem initPrefix2CM_length (N₀ startPC : ℕ) :
    (initPrefix2CM N₀ startPC).length = 2 + 8 * N₀ := by
  unfold initPrefix2CM
  rw [List.length_append, List.length_append,
    length_flatMap_const_len _ _ 8 (fun _ _ => rfl), List.length_range]
  simp; omega

private theorem prependInit2CM_haltPC (U : TwoCounterMachine) (N₀ startPC : ℕ) :
    (prependInit2CM U N₀ startPC).haltPC = U.haltPC + (2 + 8 * N₀) := by
  simp only [TwoCounterMachine.haltPC_eq, prependInit2CM, List.length_append,
    initPrefix2CM_length, List.length_map]
  omega

private theorem run_initPrefix2CM (U : TwoCounterMachine) (N₀ startPC : ℕ) :
    ∃ k > 0, stepN (prependInit2CM U N₀ startPC).step k (0, 0, 0) =
      some (startPC + (2 + 8 * N₀), 3 ^ N₀, 0) := by
  let M := prependInit2CM U N₀ startPC
  let midList : List TwoCounterInstr :=
    (List.range N₀).flatMap fun j => mul3Block (1 + 8 * j) (1 + 8 * (j + 1))
  have hflatLen : midList.length = 8 * N₀ := by
    rw [length_flatMap_const_len _ _ 8 (fun _ _ => rfl), List.length_range]; omega
  have hpref_eq : initPrefix2CM N₀ startPC =
      [.inc .c₁ 1] ++ midList ++
        [.zeroTest .c₁ (startPC + (2 + 8 * N₀)) (startPC + (2 + 8 * N₀))] := rfl
  have h0 : M.body[0]? = some (.inc .c₁ 1) := by
    simp [M, prependInit2CM, initPrefix2CM]
  have hmul_fetch : ∀ j < N₀, ∀ off < 8,
      M.body[1 + 8 * j + off]? = (mul3Block (1 + 8 * j) (1 + 8 * (j + 1)))[off]? := by
    intro j hj off hoff
    have hlen : ([TwoCounterInstr.inc .c₁ 1] ++ midList).length = 1 + 8 * N₀ := by
      simp only [List.length_append, List.length_cons, List.length_nil, hflatLen]
    simp only [M, prependInit2CM]
    rw [List.getElem?_append_left (by rw [initPrefix2CM_length]; omega), hpref_eq,
      List.getElem?_append_left (by omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    have hsub : 1 + 8 * j + off - (0 + 1) = j * 8 + off := by omega
    rw [hsub]
    have hget := getElem?_flatMap_const_len (List.range N₀)
      (fun j => mul3Block (1 + 8 * j) (1 + 8 * (j + 1))) 8 (fun _ _ => rfl) j off
      (by simpa using hj) hoff
    rw [hget, List.getElem_range]
  have hjmp : M.body[1 + 8 * N₀]? =
      some (.zeroTest .c₁ (startPC + (2 + 8 * N₀)) (startPC + (2 + 8 * N₀))) := by
    have hlen : ([TwoCounterInstr.inc .c₁ 1] ++ midList).length = 1 + 8 * N₀ := by
      simp only [List.length_append, List.length_cons, List.length_nil, hflatLen]
    simp only [M, prependInit2CM]
    rw [List.getElem?_append_left (by rw [initPrefix2CM_length]; omega), hpref_eq,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  have hmul3_step : ∀ j < N₀, ∀ c : ℕ,
      ∃ k > 0, stepN M.step k (1 + 8 * j, c, 0) = some (1 + 8 * (j + 1), 3 * c, 0) := by
    intro j hj c
    let base := 1 + 8 * j
    have hf0 : M.body[base]? = some (.zeroTest .c₁ (base + 1) (base + 5)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 0 (by omega)
    have hf1 : M.body[base + 1]? = some (.dec .c₁ (base + 2)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 1 (by omega)
    have hf2 : M.body[base + 2]? = some (.inc .c₂ (base + 3)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 2 (by omega)
    have hf3 : M.body[base + 3]? = some (.inc .c₂ (base + 4)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 3 (by omega)
    have hf4 : M.body[base + 4]? = some (.inc .c₂ base) := by
      simpa [base, mul3Block] using hmul_fetch j hj 4 (by omega)
    have hf5 : M.body[base + 5]? = some (.zeroTest .c₂ (base + 6) (1 + 8 * (j + 1))) := by
      simpa [base, mul3Block] using hmul_fetch j hj 5 (by omega)
    have hf6 : M.body[base + 6]? = some (.dec .c₂ (base + 7)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 6 (by omega)
    have hf7 : M.body[base + 7]? = some (.inc .c₁ (base + 5)) := by
      simpa [base, mul3Block] using hmul_fetch j hj 7 (by omega)
    have hlp : ∀ a d, stepN M.step (5 * a + 1) (base, a, d) = some (base + 5, 0, d + 3 * a) := by
      intro a
      induction a with
      | zero => intro d; simp [stepN_one, TwoCounterMachine.step_eq_match, hf0]
      | succ a ih =>
        intro d
        have h5 : stepN M.step 5 (base, a + 1, d) = some (base, a, d + 3) := by
          simp [stepN_succ, stepN_zero, TwoCounterMachine.step_eq_match, hf0, hf1, hf2, hf3, hf4]
        rw [show 5 * (a + 1) + 1 = 5 + (5 * a + 1) by omega, stepN_trans h5 (ih (d + 3))]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        omega
    have hcp := copyBack_c2_to_c1 M (base + 5) (1 + 8 * (j + 1)) hf5 hf6 hf7 0 (3 * c)
    rw [Nat.zero_add] at hcp
    have h1 := hlp c 0
    rw [Nat.zero_add] at h1
    exact ⟨(5 * c + 1) + (3 * (3 * c) + 1), by omega, stepN_trans h1 hcp⟩
  have hall : ∀ j ≤ N₀, ∃ k, stepN M.step k (1, 1, 0) = some (1 + 8 * j, 3 ^ j, 0) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨k₁, h1⟩ := ih (by omega)
      obtain ⟨k₂, _, h2⟩ := hmul3_step j (by omega) (3 ^ j)
      refine ⟨k₁ + k₂, ?_⟩
      simpa [pow_succ', mul_comm] using stepN_trans h1 h2
  obtain ⟨kmid, hmid⟩ := hall N₀ le_rfl
  have hs0 : stepN M.step 1 (0, 0, 0) = some (1, 1, 0) := by
    rw [stepN_one]; simp [TwoCounterMachine.step_eq_match, h0]
  have hsEnd : stepN M.step 1 (1 + 8 * N₀, 3 ^ N₀, 0) =
      some (startPC + (2 + 8 * N₀), 3 ^ N₀, 0) := by
    rw [stepN_one]; simp [TwoCounterMachine.step_eq_match, hjmp]
  exact ⟨1 + kmid + 1, by omega, stepN_trans (stepN_trans hs0 hmid) hsEnd⟩

private theorem prependInit2CM_step_shift (U : TwoCounterMachine) (N₀ startPC : ℕ)
    (cfg : ℕ × ℕ × ℕ) :
    let d := 2 + 8 * N₀
    (prependInit2CM U N₀ startPC).step (cfg.1 + d, cfg.2.1, cfg.2.2) =
      (U.step cfg).map (fun cfg' => (cfg'.1 + d, cfg'.2.1, cfg'.2.2)) := by
  intro d
  rcases cfg with ⟨pc, c, e⟩
  have hget : (prependInit2CM U N₀ startPC).body[pc + d]? =
      (U.body[pc]?).map (shiftInstr d) := by
    simp only [prependInit2CM]
    rw [List.getElem?_append_right (by rw [initPrefix2CM_length]; omega),
      initPrefix2CM_length, Nat.add_sub_cancel, List.getElem?_map]
  simp only [TwoCounterMachine.step_eq_match, hget]
  cases h : U.body[pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | inc r k => cases r <;> rfl
    | dec r k =>
      cases r
      · cases c <;> rfl
      · cases e <;> rfl
    | zeroTest r k m =>
      cases r
      · by_cases hc : c > 0 <;> simp [shiftInstr, hc]
      · by_cases he : e > 0 <;> simp [shiftInstr, he]

private theorem prependInit2CM_stepN_shift (U : TwoCounterMachine) (N₀ startPC : ℕ)
    (n : ℕ) (cfg : ℕ × ℕ × ℕ) :
    let d := 2 + 8 * N₀
    stepN (prependInit2CM U N₀ startPC).step n (cfg.1 + d, cfg.2.1, cfg.2.2) =
      (stepN U.step n cfg).map (fun cfg' => (cfg'.1 + d, cfg'.2.1, cfg'.2.2)) := by
  intro d
  induction n generalizing cfg with
  | zero => rfl
  | succ n ih =>
    rw [stepN_succ, stepN_succ, prependInit2CM_step_shift]
    cases hs : U.step cfg with
    | none => rfl
    | some mid => exact ih mid

private theorem prependInit2CM_halts_iff (U : TwoCounterMachine) (N₀ startPC : ℕ) :
    (prependInit2CM U N₀ startPC).Halts ↔
      ∃ n c d, stepN U.step n (startPC, 3 ^ N₀, 0) = some (U.haltPC, c, d) := by
  let M := prependInit2CM U N₀ startPC
  let d := 2 + 8 * N₀
  obtain ⟨k₀, hk₀, hinit⟩ := run_initPrefix2CM U N₀ startPC
  have hstuck : ∀ c e,
      (prependInit2CM U N₀ startPC).step ((prependInit2CM U N₀ startPC).haltPC, c, e) = none := by
    intro c e
    exact TwoCounterMachine.step_at_haltPC _ c e
  constructor
  · rintro ⟨c, e, hr⟩
    obtain ⟨n, hn⟩ := (reaches_iff_exists_stepN (prependInit2CM U N₀ startPC).step _ _).mp hr
    have hle : k₀ ≤ n := by
      by_contra hlt
      have hlt' : n < k₀ := Nat.not_le.mp hlt
      rw [show k₀ = n + ((k₀ - n - 1) + 1) by omega, stepN_add, hn] at hinit
      simp [stepN_succ, hstuck] at hinit
    rw [show n = k₀ + (n - k₀) by omega, stepN_add, hinit] at hn
    simp only [Option.bind_some] at hn
    rw [prependInit2CM_stepN_shift U N₀ startPC (n - k₀) (startPC, 3 ^ N₀, 0)] at hn
    cases hu : stepN U.step (n - k₀) (startPC, 3 ^ N₀, 0) with
    | none => rw [hu] at hn; cases hn
    | some cfg' =>
      rw [hu, Option.map_some, Option.some.injEq] at hn
      rcases cfg' with ⟨pc', c', e'⟩
      have hpc : pc' + d = M.haltPC := congrArg Prod.fst hn
      have hpc' : pc' = U.haltPC := by
        rw [show M.haltPC = U.haltPC + d from prependInit2CM_haltPC U N₀ startPC] at hpc
        omega
      subst hpc'
      exact ⟨n - k₀, c', e', hu⟩
  · rintro ⟨n, c, e, hu⟩
    have hsh := prependInit2CM_stepN_shift U N₀ startPC n (startPC, 3 ^ N₀, 0)
    rw [hu] at hsh
    refine ⟨c, e, (reaches_iff_exists_stepN M.step _ _).mpr ⟨k₀ + n, ?_⟩⟩
    rw [stepN_trans hinit hsh, prependInit2CM_haltPC]

private theorem primrec_twoCounterMachine_build (U : TwoCounterMachine)
    {fN fS : ℕ → ℕ} (hfN : Primrec fN) (hfS : Primrec fS) :
    Primrec (fun n => prependInit2CM U (fN n) (fS n)) := by
  have hcid : Primrec counterIdEquivBool := Primrec.of_equiv
  have hcid_symm : Primrec counterIdEquivBool.symm := Primrec.of_equiv_symm
  have hmk_inc : Primrec₂ (fun (c : CounterId) (k : ℕ) => TwoCounterInstr.inc c k) := by
    have h : (fun p : CounterId × ℕ => twoCounterInstrEquiv (.inc p.1 p.2)) =
        fun p => Sum.inl (counterIdEquivBool p.1, p.2) := rfl
    have he : Primrec (fun p : CounterId × ℕ => twoCounterInstrEquiv (.inc p.1 p.2)) := by
      rw [h]
      exact Primrec.sumInl.comp ((hcid.comp Primrec.fst).pair Primrec.snd)
    exact (Primrec.of_equiv_symm.comp he).of_eq fun p => by simp
  have hmk_dec : Primrec₂ (fun (c : CounterId) (k : ℕ) => TwoCounterInstr.dec c k) := by
    have he : Primrec (fun p : CounterId × ℕ => twoCounterInstrEquiv (.dec p.1 p.2)) :=
      Primrec.sumInr.comp (Primrec.sumInl.comp ((hcid.comp Primrec.fst).pair Primrec.snd))
    exact (Primrec.of_equiv_symm.comp he).of_eq fun p => by simp
  have hmk_zt : Primrec
      (fun p : CounterId × ℕ × ℕ => TwoCounterInstr.zeroTest p.1 p.2.1 p.2.2) := by
    have he : Primrec (fun p : CounterId × ℕ × ℕ =>
        twoCounterInstrEquiv (.zeroTest p.1 p.2.1 p.2.2)) :=
      Primrec.sumInr.comp (Primrec.sumInr.comp ((hcid.comp Primrec.fst).pair Primrec.snd))
    exact (Primrec.of_equiv_symm.comp he).of_eq fun p => by simp
  have hshift : Primrec₂ (fun (d : ℕ) (ins : TwoCounterInstr) => shiftInstr d ins) := by
    have hbr1 : Primrec₂ (fun (d : ℕ) (x : Bool × ℕ) =>
        TwoCounterInstr.inc (counterIdEquivBool.symm x.1) (x.2 + d)) :=
      hmk_inc.comp (hcid_symm.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
    have hbr2 : Primrec₂ (fun (d : ℕ) (x : Bool × ℕ) =>
        TwoCounterInstr.dec (counterIdEquivBool.symm x.1) (x.2 + d)) :=
      hmk_dec.comp (hcid_symm.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
    have hbr3 : Primrec₂ (fun (d : ℕ) (x : Bool × ℕ × ℕ) =>
        TwoCounterInstr.zeroTest (counterIdEquivBool.symm x.1) (x.2.1 + d) (x.2.2 + d)) :=
      hmk_zt.comp
        ((hcid_symm.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            Primrec.fst).pair
           (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            Primrec.fst)))
    let R2 := (Bool × ℕ) ⊕ (Bool × ℕ × ℕ)
    let R1 := (Bool × ℕ) ⊕ R2
    have hbr2' : Primrec₂ (fun (p : ℕ × R2) (x : Bool × ℕ) =>
        TwoCounterInstr.dec (counterIdEquivBool.symm x.1) (x.2 + p.1)) :=
      hbr2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hbr3' : Primrec₂ (fun (p : ℕ × R2) (x : Bool × ℕ × ℕ) =>
        TwoCounterInstr.zeroTest (counterIdEquivBool.symm x.1) (x.2.1 + p.1) (x.2.2 + p.1)) :=
      hbr3.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hright : Primrec₂ (fun (d : ℕ) (y : R2) =>
        Sum.casesOn (motive := fun _ => TwoCounterInstr) y
          (fun x => TwoCounterInstr.dec (counterIdEquivBool.symm x.1) (x.2 + d))
          (fun x => TwoCounterInstr.zeroTest (counterIdEquivBool.symm x.1)
            (x.2.1 + d) (x.2.2 + d))) :=
      Primrec.sumCasesOn (f := fun p : ℕ × R2 => p.2) Primrec.snd hbr2' hbr3'
    have hbr1' : Primrec₂ (fun (p : ℕ × R1) (x : Bool × ℕ) =>
        TwoCounterInstr.inc (counterIdEquivBool.symm x.1) (x.2 + p.1)) :=
      hbr1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hright' : Primrec₂ (fun (p : ℕ × R1) (y : R2) =>
        Sum.casesOn (motive := fun _ => TwoCounterInstr) y
          (fun x => TwoCounterInstr.dec (counterIdEquivBool.symm x.1) (x.2 + p.1))
          (fun x => TwoCounterInstr.zeroTest (counterIdEquivBool.symm x.1)
            (x.2.1 + p.1) (x.2.2 + p.1))) :=
      hright.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hcases_raw : Primrec (fun p : ℕ × R1 =>
        Sum.casesOn (motive := fun _ => TwoCounterInstr) p.2
          (fun x => TwoCounterInstr.inc (counterIdEquivBool.symm x.1) (x.2 + p.1))
          (fun y => Sum.casesOn (motive := fun _ => TwoCounterInstr) y
            (fun x => TwoCounterInstr.dec (counterIdEquivBool.symm x.1) (x.2 + p.1))
            (fun x => TwoCounterInstr.zeroTest (counterIdEquivBool.symm x.1)
              (x.2.1 + p.1) (x.2.2 + p.1)))) :=
      Primrec.sumCasesOn (f := fun p : ℕ × R1 => p.2) Primrec.snd hbr1' hright'
    have hcomp := hcases_raw.comp
      ((Primrec.fst (α := ℕ) (β := TwoCounterInstr)).pair
        ((Primrec.of_equiv (e := twoCounterInstrEquiv)).comp Primrec.snd))
    exact hcomp.of_eq fun p => by
      rcases p with ⟨d, ins⟩
      cases ins <;>
        simp [shiftInstr, twoCounterInstrEquiv_inc, twoCounterInstrEquiv_dec,
          twoCounterInstrEquiv_zeroTest]
  have hmul3 : Primrec₂ (fun (_ : ℕ) (j : ℕ) => mul3Block (1 + 8 * j) (1 + 8 * (j + 1))) := by
    have hb : Primrec (fun p : ℕ × ℕ => 1 + 8 * p.2) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 8) Primrec.snd)
    have hnxt : Primrec (fun p : ℕ × ℕ => 1 + 8 * (p.2 + 1)) :=
      Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.succ.comp Primrec.snd))
    have hadd (k : ℕ) : Primrec (fun p : ℕ × ℕ => 1 + 8 * p.2 + k) :=
      Primrec.nat_add.comp hb (Primrec.const k)
    have i0 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.zeroTest .c₁ (1 + 8 * p.2 + 1)
        (1 + 8 * p.2 + 5)) :=
      hmk_zt.comp ((Primrec.const CounterId.c₁).pair ((hadd 1).pair (hadd 5)))
    have i1 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.dec .c₁ (1 + 8 * p.2 + 2)) :=
      hmk_dec.comp (Primrec.const CounterId.c₁) (hadd 2)
    have i2 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.inc .c₂ (1 + 8 * p.2 + 3)) :=
      hmk_inc.comp (Primrec.const CounterId.c₂) (hadd 3)
    have i3 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.inc .c₂ (1 + 8 * p.2 + 4)) :=
      hmk_inc.comp (Primrec.const CounterId.c₂) (hadd 4)
    have i4 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.inc .c₂ (1 + 8 * p.2)) :=
      hmk_inc.comp (Primrec.const CounterId.c₂) hb
    have i5 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.zeroTest .c₂ (1 + 8 * p.2 + 6)
        (1 + 8 * (p.2 + 1))) :=
      hmk_zt.comp ((Primrec.const CounterId.c₂).pair ((hadd 6).pair hnxt))
    have i6 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.dec .c₂ (1 + 8 * p.2 + 7)) :=
      hmk_dec.comp (Primrec.const CounterId.c₂) (hadd 7)
    have i7 : Primrec (fun p : ℕ × ℕ => TwoCounterInstr.inc .c₁ (1 + 8 * p.2 + 5)) :=
      hmk_inc.comp (Primrec.const CounterId.c₁) (hadd 5)
    exact Primrec.list_cons.comp i0 (Primrec.list_cons.comp i1 (Primrec.list_cons.comp i2
      (Primrec.list_cons.comp i3 (Primrec.list_cons.comp i4 (Primrec.list_cons.comp i5
        (Primrec.list_cons.comp i6 (Primrec.list_cons.comp i7 (Primrec.const []))))))))
  have hprefLen : Primrec (fun n => 2 + 8 * fN n) :=
    Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 8) hfN)
  have hdst : Primrec (fun n => fS n + (2 + 8 * fN n)) :=
    Primrec.nat_add.comp hfS hprefLen
  have hpref : Primrec (fun n => initPrefix2CM (fN n) (fS n)) := by
    have hmid := Primrec.list_flatMap (Primrec.list_range.comp hfN) hmul3
    have hlast : Primrec (fun n =>
        [TwoCounterInstr.zeroTest .c₁ (fS n + (2 + 8 * fN n)) (fS n + (2 + 8 * fN n))]) :=
      Primrec.list_cons.comp
        (hmk_zt.comp ((Primrec.const CounterId.c₁).pair (hdst.pair hdst))) (Primrec.const [])
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [TwoCounterInstr.inc CounterId.c₁ 1]) hmid) hlast
  have htail : Primrec (fun n => U.body.map (shiftInstr (2 + 8 * fN n))) :=
    Primrec.list_map (Primrec.const U.body)
      (hshift.comp (hprefLen.comp Primrec.fst) Primrec.snd)
  have hbody : Primrec (fun n =>
      initPrefix2CM (fN n) (fS n) ++ U.body.map (shiftInstr (2 + 8 * fN n))) :=
    Primrec.list_append.comp hpref htail
  exact (Primrec.of_equiv_symm (e := twoCounterMachineEquiv)).comp hbody

/-- **Appendix B (`main.tex:1148-1149`)**: The halting problem for two-counter machines is
undecidable. -/
theorem not_computablePred_twoCounterHalts :
    ¬ ComputablePred TwoCounterMachine.Halts := by
  classical
  let Γ₀ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
  let Λ₀ := (TM0.Universal.S₀ : Set (TM1to0.Λ' TM0.Universal.M₁))
  let M3 := compileTM0To3CM (Γ := Γ₀) (Λ := Λ₀) TM0.Universal.M₀'
  let U := compile3to2 M3
  let B := baseB Γ₀
  let S := tmStride B
  let fN : ℕ → ℕ := fun n => encSymList (Γ := Γ₀) (TM0.Universal.input n).tail
  let fS : ℕ → ℕ := fun n =>
    ((Fintype.equivFin Λ₀ default).val * B +
      (symToFin (Γ := Γ₀) (TM0.Universal.input n).headI).val) * S * stride32
  let reduce : Nat.Partrec.Code → TwoCounterMachine := fun c =>
    let n := Encodable.encode c
    prependInit2CM U (fN n) (fS n)
  have hfN : Primrec fN := by
    have hsym : Primrec (fun g : Γ₀ => (symToFin (Γ := Γ₀) g).val) := Primrec.dom_finite _
    have hstep : Primrec₂ (fun (_ : List Γ₀) (p : Γ₀ × ℕ) =>
        (symToFin (Γ := Γ₀) p.1).val + B * p.2) :=
      Primrec.nat_add.comp (hsym.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.const B) (Primrec.snd.comp Primrec.snd))
    have hfold : Primrec (fun l : List Γ₀ =>
        l.foldr (fun g acc => (symToFin (Γ := Γ₀) g).val + B * acc) 0) :=
      Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
    exact hfold.comp (Primrec.list_tail.comp TM0.Universal.primrec_input)
  have hfS : Primrec fS := by
    have hhead : Primrec (fun n => (symToFin (Γ := Γ₀) (TM0.Universal.input n).headI).val) :=
      (Primrec.dom_finite (fun g : Γ₀ => (symToFin (Γ := Γ₀) g).val)).comp
        (Primrec.list_headI.comp TM0.Universal.primrec_input)
    exact Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.const ((Fintype.equivFin Λ₀ default).val * B)) hhead)
        (Primrec.const S))
      (Primrec.const stride32)
  have hred_comp : Computable reduce :=
    ((primrec_twoCounterMachine_build U hfN hfS).comp Primrec.encode).to_comp
  have hiff : ∀ c : Nat.Partrec.Code, (reduce c).Halts ↔ (c.eval 0).Dom := by
    intro c
    let n := Encodable.encode c
    have htm_iff : (TM0.eval TM0.Universal.M₀' (TM0.Universal.input n)).Dom ↔ (c.eval 0).Dom := by
      rw [TM0.Universal.eval_dom_iff n, Denumerable.ofNat_encode]
    rw [← htm_iff]
    change (prependInit2CM U (fN n) (fS n)).Halts ↔ _
    rw [prependInit2CM_halts_iff]
    have hinit_eq : encCfg32 (encTM0Cfg3 (TM0.init (Λ := Λ₀) (TM0.Universal.input n))) =
        (fS n, 3 ^ fN n, 0) := by
      simp only [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk', ListBlank.head_mk, ListBlank.tail_mk,
        encTM0Cfg3, encCfg32_mk, encListBlank_mk, fS, fN, B, S]
      have h0 : encSymList (Γ := Γ₀) [] = 0 := rfl
      rw [h0]
      simp only [pow_zero, one_mul, mul_one, Prod.mk.injEq, and_true]
      rfl
    have hsim := det_sim_halts_iff (TM0.step TM0.Universal.M₀') U.step
      (fun cfg => encCfg32 (encTM0Cfg3 cfg))
      (fun cfg2 => cfg2.1 = U.haltPC)
      (fun cfg2 h => by rcases cfg2 with ⟨pc, c₁, c₂⟩; simp only at h; subst h
                        exact TwoCounterMachine.step_at_haltPC U c₁ c₂)
      (fun cfg cfg' hstep => by
        have h3 := compileTM0To3CM_sim TM0.Universal.M₀' cfg
        rw [hstep] at h3
        obtain ⟨k₃, hk₃, h3'⟩ := h3
        exact compile3to2_stepN M3 hk₃ h3')
      (fun cfg hnone => by
        have h3 := compileTM0To3CM_sim TM0.Universal.M₀' cfg
        rw [hnone] at h3
        obtain ⟨k₃, hk₃, r₀, r₁, r₂, h3'⟩ := h3
        obtain ⟨k₂, _, h2'⟩ := compile3to2_stepN M3 hk₃ h3'
        exact ⟨k₂, encCfg32 (M3.haltPC, r₀, r₁, r₂), h2', (compile3to2_haltPC M3).symm⟩)
      (TM0.init (Λ := Λ₀) (TM0.Universal.input n))
    rw [hinit_eq] at hsim
    rw [TM0.eval, Part.map_Dom, hsim]
    constructor
    · rintro ⟨m, c₁, c₂, hm⟩
      exact ⟨m, (U.haltPC, c₁, c₂), hm, rfl⟩
    · rintro ⟨m, ⟨pc, c₁, c₂⟩, hm, hpc⟩
      simp only at hpc; subst hpc
      exact ⟨m, c₁, c₂, hm⟩
  intro hcomp
  rcases hcomp with ⟨inst, hc⟩
  have hhalting : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom := by
    have hdec : DecidablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom :=
      fun c => decidable_of_iff (reduce c).Halts (hiff c)
    refine ⟨hdec, (hc.comp hred_comp).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    exact hiff c
  exact ComputablePred.halting_problem 0 hhalting

end

end Papers.arxiv_1910_09072
