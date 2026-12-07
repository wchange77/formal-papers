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
import Papers.arxiv_2207_08244.BoundTrace
import Papers.arxiv_2207_08244.BoundSimulation

/-!
# Disproof of the Theorem 1 Polynomial Convergence-Time Bound

This module proves a 35-vertex counterexample (`theorem1_poly_bound_counterexample`) refuting the
explicit polynomial upper bound `1 + \mathcal{D}_{max}^+ + n^2 + (n - 1) m^2` claimed in
Theorem 1 (`\label{PROP1_max}`, `main.tex:663-667`) of `arXiv:2207.08244v1` under standard Lean
axioms. (Qualitative finite-time convergence and transmission stopping remain true and are proved
in `Convergence.lean`; counterexamples to Proposition 1 are in `PrivacyDisproof.lean`.)

## Main declarations

- `Papers.arxiv_2207_08244.theorem1_poly_bound_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2207.08244v1`):
  - Theorem 1 (`\label{PROP1_max}`, lines 663-667): `theorem1_poly_bound_counterexample`

## Formalization Notes

See `README.md#formalization-notes` for details of the binary-counter counterexample showing
exponential convergence
time exceeding `1 + \mathcal{D}_{max}^+ + n^2 + (n - 1) m^2`.
-/

public section

namespace Papers.arxiv_2207_08244

section BinaryCounterPhase

private lemma mod_pow_eq_of_lt {a i k : ℕ} (hik : i < k) :
    (a % 2 ^ k / 2 ^ i) % 2 = (a / 2 ^ i) % 2 := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - i - 1) * 2 ^ i := by
    calc 2 ^ k = 2 ^ (1 + (k - i - 1) + i) := by congr 1; omega
      _ = 2 ^ 1 * 2 ^ (k - i - 1) * 2 ^ i := by simp [Nat.pow_add]
      _ = 2 * 2 ^ (k - i - 1) * 2 ^ i := by simp
  have hdm : a = a % 2 ^ k + 2 ^ i * (2 * (2 ^ (k - i - 1) * (a / 2 ^ k))) := by
    calc a = 2 ^ k * (a / 2 ^ k) + a % 2 ^ k := (Nat.div_add_mod a (2 ^ k)).symm
      _ = (2 * 2 ^ (k - i - 1) * 2 ^ i) * (a / 2 ^ k) + a % 2 ^ k := by rw [hpow]
      _ = a % 2 ^ k + 2 ^ i * (2 * (2 ^ (k - i - 1) * (a / 2 ^ k))) := by ring
  conv_rhs => rw [hdm]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private lemma div_pow_two_add {a k : ℕ} (ha : (a / 2 ^ k) % 2 = 0) (i : ℕ) :
    ((a + 2 ^ k) / 2 ^ i) % 2 = if i = k then 1 else (a / 2 ^ i) % 2 := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · simp only [hik.ne, ↓reduceIte]
    have hpow : 2 ^ k = 2 * 2 ^ (k - i - 1) * 2 ^ i := by
      calc 2 ^ k = 2 ^ (1 + (k - i - 1) + i) := by congr 1; omega
        _ = 2 ^ 1 * 2 ^ (k - i - 1) * 2 ^ i := by simp [Nat.pow_add]
        _ = 2 * 2 ^ (k - i - 1) * 2 ^ i := by simp
    rw [hpow, show 2 * 2 ^ (k - i - 1) * 2 ^ i = 2 ^ i * (2 * 2 ^ (k - i - 1)) by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  · simp only [↓reduceIte]
    rw [show a + 2 ^ i = a + 1 * 2 ^ i by ring, Nat.add_mul_div_right _ _ (by positivity)]
    omega
  · simp only [hki.ne', ↓reduceIte]
    have hpow : 2 ^ i = 2 * 2 ^ (i - k - 1) * 2 ^ k := by
      calc 2 ^ i = 2 ^ (1 + (i - k - 1) + k) := by congr 1; omega
        _ = 2 ^ 1 * 2 ^ (i - k - 1) * 2 ^ k := by simp [Nat.pow_add]
        _ = 2 * 2 ^ (i - k - 1) * 2 ^ k := by simp
    let b := a % 2 ^ i
    have hb_lt : b < 2 ^ i := Nat.mod_lt a (by positivity)
    have hb_div : (b / 2 ^ k) % 2 = 0 := by rw [mod_pow_eq_of_lt hki, ha]
    have hq_lt : b / 2 ^ k < 2 * 2 ^ (i - k - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [hb_lt, hpow]
    have hq_le : b / 2 ^ k + 2 ≤ 2 * 2 ^ (i - k - 1) := by omega
    have hb_add_lt : b + 2 ^ k < 2 ^ i := by
      have hdecomp : b = 2 ^ k * (b / 2 ^ k) + b % 2 ^ k := (Nat.div_add_mod b (2 ^ k)).symm
      have hmod : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (by positivity)
      calc b + 2 ^ k = 2 ^ k * (b / 2 ^ k + 1) + b % 2 ^ k := by linarith
        _ < 2 ^ k * (b / 2 ^ k + 2) := by linarith
        _ ≤ 2 ^ k * (2 * 2 ^ (i - k - 1)) := Nat.mul_le_mul_left _ hq_le
        _ = 2 ^ i := by rw [hpow]; ring
    have ha_decomp : a + 2 ^ k = (b + 2 ^ k) + 2 ^ i * (a / 2 ^ i) := by
      have := Nat.div_add_mod a (2 ^ i)
      dsimp only [b]; linarith
    rw [ha_decomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb_add_lt, zero_add]

private lemma div_pow_two_sub {a k : ℕ} (ha : (a / 2 ^ k) % 2 = 1) (i : ℕ) :
    ((a - 2 ^ k) / 2 ^ i) % 2 = if i = k then 0 else (a / 2 ^ i) % 2 := by
  have h1 : 1 ≤ a / 2 ^ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at ha
  have hle : 2 ^ k ≤ a := by
    calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * (a / 2 ^ k) := Nat.mul_le_mul_left _ h1
      _ ≤ a := Nat.mul_div_le a (2 ^ k)
  have hsub_add : (a - 2 ^ k) + 2 ^ k = a := Nat.sub_add_cancel hle
  have hsub_div : ((a - 2 ^ k) / 2 ^ k) % 2 = 0 := by
    have hq : a / 2 ^ k = (a - 2 ^ k) / 2 ^ k + 1 := by
      conv_lhs => rw [← hsub_add, show a - 2 ^ k + 2 ^ k = (a - 2 ^ k) + 1 * 2 ^ k by ring]
      exact Nat.add_mul_div_right _ _ (by positivity)
    omega
  have hadd := div_pow_two_add hsub_div i
  rw [hsub_add] at hadd
  split_ifs with h
  · subst h; exact hsub_div
  · simp only [h, ↓reduceIte] at hadd; exact hadd.symm

private def CounterPhase (p t bits : ℕ) (st : FastState) : Prop :=
  p ≤ 15 ∧ t ≤ 15 ∧ t ≠ p ∧
  (p = 0 → t = 1) ∧
  (1 ≤ p → t = 0 ∨ t = p + 1) ∧
  (∀ j < 35,
    (fastGet st j).ys = 4018 ∧
    (fastGet st j).zs = 78 ∧
    4 ≤ (fastGet st j).subCnt ∧
    (fastGet st j).bcast = false) ∧
  (∀ j < 34, (fastGet st j).yBuf = 0 ∧ (fastGet st j).zBuf = 0) ∧
  (fastGet st 34).yBuf = 4018 ∧ (fastGet st 34).zBuf = 78 ∧
  (fastGet st p).outMass = some (t, -18, 62) ∧
  (∀ i < 35, i ≠ p → (fastGet st i).outMass = none) ∧
  (∀ i, 1 ≤ i → i ≤ 15 → (fastGet st i).rrPtr = (bits / 2 ^ (i - 1)) % 2)

private lemma mem_inNbrs_of_edge (p t : ℕ) (hp : p ≤ 15) (ht : t ≤ 15)
    (h0 : p = 0 → t = 1) (h1 : 1 ≤ p → t = 0 ∨ t = p + 1) : p ∈ inNbrs t := by
  have hfin : ∀ a b : Fin 16,
      (a.1 = 0 → b.1 = 1) → (1 ≤ a.1 → b.1 = 0 ∨ b.1 = a.1 + 1) → a.1 ∈ inNbrs b.1 := by
    decide
  exact hfin ⟨p, by omega⟩ ⟨t, by omega⟩ h0 h1

private lemma inNbrs_lt_35 (j : ℕ) (hj : j < 35) :
    (inNbrs j).Nodup ∧ ∀ i ∈ inNbrs j, i < 35 := by
  have h := inNbrs_spec ⟨j, hj⟩
  exact ⟨h.1, h.2.1⟩

private lemma list_sum_map_eq_single {M : Type*} [AddCommMonoid M]
    (L : List ℕ) (hnd : L.Nodup) {p : ℕ} (hp : p ∈ L) (g : ℕ → M)
    (hother : ∀ i ∈ L, i ≠ p → g i = 0) : (L.map g).sum = g p := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hrest : (L.map g).sum = 0 := List.sum_eq_zero fun y hy ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
        exact hother i (by simp [hi]) (fun heq ↦ hnd.1 (heq ▸ hi))
      rw [hrest, add_zero]
    · have ha0 : g a = 0 := hother a (by simp) (fun heq ↦ hnd.1 (heq ▸ hp'))
      rw [ha0, zero_add]
      exact ih hnd.2 hp' (fun i hi hne ↦ hother i (by simp [hi]) hne)

private lemma fastStep_counterPhase_node {p t bits : ℕ} {st : FastState}
    (h : CounterPhase p t bits st) {j : ℕ} (hj : j < 35) :
    let nj := fastGet st j
    let nj' := fastGet (fastStep st) j
    (j ≠ t →
      nj'.yBuf = nj.yBuf ∧ nj'.zBuf = nj.zBuf ∧ nj'.ys = 4018 ∧ nj'.zs = 78 ∧
      nj'.subCnt = nj.subCnt ∧ nj'.rrPtr = nj.rrPtr ∧ nj'.outMass = none ∧
      nj'.bcast = false) ∧
    (j = t →
      nj'.yBuf = 0 ∧ nj'.zBuf = 0 ∧ nj'.ys = 4018 ∧ nj'.zs = 78 ∧
      nj'.subCnt = nj.subCnt + 1 ∧
      nj'.rrPtr = (nj.rrPtr + 1) % (if t = 0 then 1 else 2) ∧
      nj'.outMass = some (counterOutTarget t nj.rrPtr, -18, 62) ∧
      nj'.bcast = false) := by
  rcases h with ⟨hp15, ht15, hne, h0, h1, hAll, hBuf, hy34, hz34, homP, homNone, _⟩
  obtain ⟨hys, hzs, hsc, hbc⟩ := hAll j hj
  obtain ⟨hnd, hlt⟩ := inNbrs_lt_35 j hj
  have hrx0 : ∀ i < 35, nRxZ st i = 0 ∧ nRxY st i = 0 := fun i hi ↦ by
    have hbi := (hAll i hi).2.2.2
    simp [nRxZ_def, nRxY_def, hbi]
  set nj := fastGet st j
  set acc := (inNbrs j).foldl (foldStep st j) ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
  have he1 : acc.e1Z = 78 ∧ acc.e1Y = 4018 := by
    obtain ⟨hs, _, hc⟩ :=
      foldStep_e1 st j (inNbrs j) ⟨false, nj.yBuf, nj.zBuf, nj.zs, nj.ys⟩
    change toLex (nj.zs, nj.ys) ≤ toLex (acc.e1Z, acc.e1Y) at hs
    change toLex (acc.e1Z, acc.e1Y) = toLex (nj.zs, nj.ys) ∨
      ∃ i ∈ inNbrs j, toLex (acc.e1Z, acc.e1Y) = toLex (nRxZ st i, nRxY st i) at hc
    rw [hzs, hys] at hs hc
    rcases hc with heq | ⟨i, hi, heq⟩
    · exact Prod.mk.inj (toLex.injective heq)
    · rw [(hrx0 i (hlt i hi)).1, (hrx0 i (hlt i hi)).2] at heq
      rw [heq] at hs
      exfalso
      rcases Prod.Lex.le_iff.mp hs with hlt' | ⟨heq0, _⟩
      · exact absurd hlt' (by decide)
      · exact absurd heq0 (by decide)
  have huz0 : counterUzNat nj.subCnt = 0 := by
    simp only [counterUzNat_def, Nat.ble_eq]
    split_ifs with hs
    · omega
    · rfl
  have huy0 : counterUyNat j nj.subCnt = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hsc
    have hsc4 : nj.subCnt = m + 4 := by omega
    simp only [counterUyNat_def, hsc4]
    split_ifs <;> rfl
  have hstep_node : fastGet (fastStep st) j =
      (let etc1 := fastLexLt nj.zs nj.ys acc.e1Z acc.e1Y
       let etc2 := fastLexLt acc.e1Z acc.e1Y acc.zP acc.yP
       let nsZ := if acc.trig then (if etc2 then acc.zP else acc.e1Z) else nj.zs
       let nsY := if acc.trig then (if etc2 then acc.yP else acc.e1Y) else nj.ys
       let sBr := acc.trig && (etc1 || etc2)
       let etc3 := (Nat.blt 0 acc.zP && Nat.blt acc.zP nsZ) ||
         (Nat.beq acc.zP nsZ && intLt acc.yP nsY)
       let mTr := (acc.trig && etc3) || Nat.beq (counterUzNat nj.subCnt) 1
       let outDeg := if Nat.beq j 0 || (Nat.ble 16 j && Nat.ble j 33) then 1 else 2
       { yBuf := if mTr then 0 else acc.yP
         zBuf := if mTr then 0 else acc.zP
         ys := nsY
         zs := nsZ
         subCnt := if mTr then nj.subCnt + 1 else nj.subCnt
         rrPtr := if mTr then (nj.rrPtr + 1) % outDeg else nj.rrPtr
         outMass := if mTr then
           some (counterOutTarget j nj.rrPtr, acc.yP + counterUyNat j nj.subCnt,
             acc.zP + counterUzNat nj.subCnt) else none
         bcast := sBr }) := by
    simp only [fastStep_def, fastGet_fastOfFn _ j hj, fastStepNode_lt _ hj]
    rfl
  constructor
  · intro hjt
    have hno_hasM : ∀ i ∈ inNbrs j, nHasM st j i = false := fun i hi ↦ by
      have hi35 := hlt i hi
      simp only [nHasM_def]
      by_cases hip : i = p
      · subst hip; rw [homP, Bool.eq_false_iff]; intro heq; exact hjt.symm (Nat.beq_eq.mp heq)
      · rw [homNone i hi35 hip]
    have hno_ym : ∀ i ∈ inNbrs j, nYm st j i = 0 := fun i hi ↦ by
      have hi35 := hlt i hi
      simp only [nYm_def]
      by_cases hip : i = p
      · subst hip; rw [homP]; simp [Nat.beq_eq, hjt.symm]
      · rw [homNone i hi35 hip]
    have hno_zm : ∀ i ∈ inNbrs j, nZm st j i = 0 := fun i hi ↦ by
      have hi35 := hlt i hi
      simp only [nZm_def]
      by_cases hip : i = p
      · subst hip; rw [homP]; simp [Nat.beq_eq, hjt.symm]
      · rw [homNone i hi35 hip]
    have htrig : acc.trig = false := by
      rw [Bool.eq_false_iff]; intro ht'
      rw [foldStep_trig] at ht'
      rcases ht' with hf | ⟨i, hi, hm | hrx⟩
      · simp at hf
      · exact Bool.false_ne_true ((hno_hasM i hi).symm.trans hm)
      · exact hrx (hrx0 i (hlt i hi)).1
    have hyp : acc.yP = nj.yBuf := by
      rw [foldStep_yP]
      have h0' : ((inNbrs j).map (nYm st j)).sum = 0 := List.sum_eq_zero fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hno_ym i hi
      dsimp only; rw [h0', add_zero]
    have hzp : acc.zP = nj.zBuf := by
      rw [foldStep_zP]
      have h0' : ((inNbrs j).map (nZm st j)).sum = 0 := List.sum_eq_zero fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hno_zm i hi
      dsimp only; rw [h0', add_zero]
    have hnj' : fastGet (fastStep st) j =
        ⟨nj.yBuf, nj.zBuf, 4018, 78, nj.subCnt, nj.rrPtr, none, false⟩ := by
      rw [hstep_node]
      simp [htrig, hyp, hzp, huz0, hys, hzs]
    rw [hnj']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro hjt
    subst hjt
    have hmem : p ∈ inNbrs j := mem_inNbrs_of_edge p j hp15 ht15 h0 h1
    have hym : acc.yP = -18 := by
      rw [foldStep_yP, list_sum_map_eq_single (inNbrs j) hnd hmem (nYm st j) fun i hi hip ↦ by
        simp only [nYm_def, homNone i (hlt i hi) hip]]
      dsimp only
      have hjb := hBuf j (by omega)
      rw [hjb.1, zero_add]
      simp [nYm_def, homP]
    have hzm : acc.zP = 62 := by
      rw [foldStep_zP, list_sum_map_eq_single (inNbrs j) hnd hmem (nZm st j) fun i hi hip ↦ by
        simp only [nZm_def, homNone i (hlt i hi) hip]]
      dsimp only
      have hjb := hBuf j (by omega)
      rw [hjb.2, zero_add]
      simp [nZm_def, homP]
    have htrig : acc.trig = true := by
      rw [foldStep_trig]
      right
      refine ⟨p, hmem, Or.inl ?_⟩
      simp [nHasM_def, homP]
    have he1Z : acc.e1Z = 78 := he1.1
    have he1Y : acc.e1Y = 4018 := he1.2
    have hetc1 : fastLexLt nj.zs nj.ys acc.e1Z acc.e1Y = false := by
      rw [hzs, hys, he1Z, he1Y]; decide
    have hetc2 : fastLexLt acc.e1Z acc.e1Y acc.zP acc.yP = false := by
      rw [he1Z, he1Y, hzm, hym]; decide
    have hetc3 : ((Nat.blt 0 acc.zP && Nat.blt acc.zP 78) ||
        (Nat.beq acc.zP 78 && intLt acc.yP 4018)) = true := by
      rw [hzm, hym]; decide
    have hout : (if Nat.beq j 0 || (Nat.ble 16 j && Nat.ble j 33) then 1 else 2) =
        if j = 0 then 1 else 2 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
      split_ifs <;> omega
    have hnj' : fastGet (fastStep st) j =
        ⟨0, 0, 4018, 78, nj.subCnt + 1, (nj.rrPtr + 1) % (if j = 0 then 1 else 2),
          some (counterOutTarget j nj.rrPtr, -18, 62), false⟩ := by
      rw [hstep_node]
      dsimp only
      rw [hetc1, hetc2, htrig]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [he1Z, he1Y, hetc3, hym, hzm, huy0, huz0, hout]
      simp
    rw [hnj']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma counterPhase_step_to_zero {p t bits : ℕ} {st : FastState}
    (h : CounterPhase p t bits st) (ht0 : t = 0) :
    CounterPhase 0 1 bits (fastStep st) := by
  subst ht0
  have ⟨_, _, _, _, _, hAll, hBuf, hy34, hz34, _, _, hrr⟩ := h
  have hn0 := (fastStep_counterPhase_node h (by omega : 0 < 35)).2 rfl
  refine ⟨by omega, by omega, by omega, fun _ ↦ rfl, fun h1 ↦ by omega, fun j hj ↦ ?_,
    fun j hj ↦ ?_, ?_, ?_, ?_, fun i hi hne0 ↦ ?_, fun i hi1 hi15 ↦ ?_⟩
  · by_cases hj0 : j = 0
    · subst hj0
      have hsc0 := (hAll 0 hj).2.2.1
      exact ⟨hn0.2.2.1, hn0.2.2.2.1, by omega, hn0.2.2.2.2.2.2.2⟩
    · have hnj := (fastStep_counterPhase_node h hj).1 hj0
      have hscj := (hAll j hj).2.2.1
      exact ⟨hnj.2.2.1, hnj.2.2.2.1, by omega, hnj.2.2.2.2.2.2.2⟩
  · by_cases hj0 : j = 0
    · subst hj0; exact ⟨hn0.1, hn0.2.1⟩
    · have hnj := (fastStep_counterPhase_node h (by omega : j < 35)).1 hj0
      have hjb := hBuf j hj
      exact ⟨hnj.1.trans hjb.1, hnj.2.1.trans hjb.2⟩
  · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).1.trans hy34
  · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).2.1.trans hz34
  · rw [hn0.2.2.2.2.2.2.1]; rfl
  · exact ((fastStep_counterPhase_node h hi).1 hne0).2.2.2.2.2.2.1
  · have hni := (fastStep_counterPhase_node h (by omega : i < 35)).1 (by omega)
    exact hni.2.2.2.2.2.1.trans (hrr i hi1 hi15)

private lemma counterPhase_step_to_pos {p t bits : ℕ} {st : FastState}
    (h : CounterPhase p t bits st) (ht1 : 1 ≤ t) (ht15 : t ≤ 15) :
    let b := (bits / 2 ^ (t - 1)) % 2
    (b = 0 → CounterPhase t 0 (bits + 2 ^ (t - 1)) (fastStep st)) ∧
    (b = 1 → t < 15 → CounterPhase t (t + 1) (bits - 2 ^ (t - 1)) (fastStep st)) := by
  have ⟨_, _, _, _, _, hAll, hBuf, hy34, hz34, _, _, hrr⟩ := h
  have hnt := (fastStep_counterPhase_node h (by omega : t < 35)).2 rfl
  have ht0 : t ≠ 0 := by omega
  have hrr_t : (fastGet st t).rrPtr = (bits / 2 ^ (t - 1)) % 2 := hrr t ht1 ht15
  constructor
  · intro hb0
    refine ⟨ht15, by omega, ht0.symm, fun h0 ↦ by omega, fun _ ↦ Or.inl rfl,
      fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, fun i hi hnet ↦ ?_, fun i hi1 hi15 ↦ ?_⟩
    · by_cases hjt : j = t
      · subst hjt
        have hsct := (hAll j hj).2.2.1
        exact ⟨hnt.2.2.1, hnt.2.2.2.1, by omega, hnt.2.2.2.2.2.2.2⟩
      · have hnj := (fastStep_counterPhase_node h hj).1 hjt
        have hscj := (hAll j hj).2.2.1
        exact ⟨hnj.2.2.1, hnj.2.2.2.1, by omega, hnj.2.2.2.2.2.2.2⟩
    · by_cases hjt : j = t
      · subst hjt; exact ⟨hnt.1, hnt.2.1⟩
      · have hnj := (fastStep_counterPhase_node h (by omega : j < 35)).1 hjt
        have hjb := hBuf j hj
        exact ⟨hnj.1.trans hjb.1, hnj.2.1.trans hjb.2⟩
    · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).1.trans hy34
    · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).2.1.trans hz34
    · rw [hnt.2.2.2.2.2.2.1, hrr_t, hb0]
      have hout : counterOutTarget t 0 = 0 := by
        simp [counterOutTarget_def]; split_ifs <;> omega
      rw [hout]
    · exact ((fastStep_counterPhase_node h hi).1 hnet).2.2.2.2.2.2.1
    · rw [div_pow_two_add hb0 (i - 1)]
      by_cases hit : i = t
      · subst hit
        simp only [↓reduceIte, hnt.2.2.2.2.2.1, ht0, hrr_t, hb0]
      · have hne' : i - 1 ≠ t - 1 := by omega
        simp only [hne', ↓reduceIte]
        exact ((fastStep_counterPhase_node h (by omega : i < 35)).1 hit).2.2.2.2.2.1.trans
          (hrr i hi1 hi15)
  · intro hb1 hlt15
    refine ⟨ht15, by omega, by omega, fun h0 ↦ by omega, fun _ ↦ Or.inr rfl,
      fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, fun i hi hnet ↦ ?_, fun i hi1 hi15 ↦ ?_⟩
    · by_cases hjt : j = t
      · subst hjt
        have hsct := (hAll j hj).2.2.1
        exact ⟨hnt.2.2.1, hnt.2.2.2.1, by omega, hnt.2.2.2.2.2.2.2⟩
      · have hnj := (fastStep_counterPhase_node h hj).1 hjt
        have hscj := (hAll j hj).2.2.1
        exact ⟨hnj.2.2.1, hnj.2.2.2.1, by omega, hnj.2.2.2.2.2.2.2⟩
    · by_cases hjt : j = t
      · subst hjt; exact ⟨hnt.1, hnt.2.1⟩
      · have hnj := (fastStep_counterPhase_node h (by omega : j < 35)).1 hjt
        have hjb := hBuf j hj
        exact ⟨hnj.1.trans hjb.1, hnj.2.1.trans hjb.2⟩
    · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).1.trans hy34
    · exact ((fastStep_counterPhase_node h (by omega : 34 < 35)).1 (by omega)).2.1.trans hz34
    · rw [hnt.2.2.2.2.2.2.1, hrr_t, hb1]
      have hout : counterOutTarget t 1 = t + 1 := by
        simp [counterOutTarget_def]; split_ifs <;> omega
      rw [hout]
    · exact ((fastStep_counterPhase_node h hi).1 hnet).2.2.2.2.2.2.1
    · rw [div_pow_two_sub hb1 (i - 1)]
      by_cases hit : i = t
      · subst hit
        simp only [↓reduceIte, hnt.2.2.2.2.2.1, ht0, hrr_t, hb1]
      · have hne' : i - 1 ≠ t - 1 := by omega
        simp only [hne', ↓reduceIte]
        exact ((fastStep_counterPhase_node h (by omega : i < 35)).1 hit).2.2.2.2.2.1.trans
          (hrr i hi1 hi15)

private def trailOnes (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 + trailOnes (n / 2) else 0
termination_by n
decreasing_by omega

private lemma trailOnes_spec (n : ℕ) :
    (∀ r < trailOnes n, (n / 2 ^ r) % 2 = 1) ∧ (n / 2 ^ (trailOnes n)) % 2 = 0 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rw [trailOnes]
  split_ifs with h1
  · have hlt : n / 2 < n := by omega
    obtain ⟨h_lt, h_eq⟩ := ih (n / 2) hlt
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · cases r with
      | zero => simpa using h1
      | succ r' =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact h_lt r' (by omega)
    · rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      exact h_eq
  · exact ⟨fun r hr ↦ by omega, by simpa using Nat.mod_two_ne_one.mp h1⟩

private lemma mod_pow_two_sub_one {n m : ℕ} (h : ∀ r < m, (n / 2 ^ r) % 2 = 1) :
    ∀ k ≤ m, n % 2 ^ k = 2 ^ k - 1 := by
  intro k hk
  induction k with
  | zero => exact Nat.mod_one n
  | succ k ih =>
    have hk1 : (n / 2 ^ k) % 2 = 1 := h k (by omega)
    have h1 := ih (by omega)
    have hd1 : n % 2 ^ (k + 1) / 2 ^ k = 1 := by
      rw [pow_succ', Nat.mul_comm 2 (2 ^ k), Nat.mod_mul, Nat.add_div_eq_of_add_mod_lt]
      · simp [Nat.div_eq_of_lt (Nat.mod_lt n (by positivity : 0 < 2 ^ k)), hk1]
      · simp [Nat.mod_lt n (by positivity : 0 < 2 ^ k)]
    have hd2 : n % 2 ^ (k + 1) % 2 ^ k = 2 ^ k - 1 := by
      rw [pow_succ, Nat.mod_mul_right_mod, h1]
    have hdm := Nat.div_add_mod (n % 2 ^ (k + 1)) (2 ^ k)
    rw [hd1, hd2, mul_one] at hdm
    rw [← hdm, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

private lemma trailOnes_lt_of_lt {n : ℕ} (hn : n < 32767) : trailOnes n < 15 := by
  by_contra hge
  push Not at hge
  obtain ⟨h_lt, _⟩ := trailOnes_spec n
  have h15 := mod_pow_two_sub_one (fun r hr ↦ h_lt r (by omega)) 15 le_rfl
  have hle : n % 2 ^ 15 ≤ n := Nat.mod_le n _
  norm_num at h15
  omega

private lemma cycle_bits_step {bits : ℕ} (hbits : bits < 32767) {st : FastState}
    (h0 : CounterPhase 0 1 bits st) :
    CounterPhase 0 1 (bits + 1) (fastStepN (trailOnes bits + 2) st) ∧
      ∀ r ≤ trailOnes bits + 2,
        (fastGet (fastStepN r st) 0).ys = 4018 ∧
        (fastGet (fastStepN r st) 0).zs = 78 := by
  set m := trailOnes bits
  have hm15 : m < 15 := trailOnes_lt_of_lt hbits
  obtain ⟨h_lt, h_eq⟩ := trailOnes_spec bits
  have hmid : ∀ r ≤ m, CounterPhase r (r + 1) (bits - (2 ^ r - 1)) (fastStepN r st) ∧
      (∀ s ≤ r, (fastGet (fastStepN s st) 0).ys = 4018 ∧
        (fastGet (fastStepN s st) 0).zs = 78) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨h0, fun s hs ↦ ?_⟩
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      exact ⟨(h0.2.2.2.2.2.1 0 (by omega)).1, (h0.2.2.2.2.2.1 0 (by omega)).2.1⟩
    | succ r ih =>
      obtain ⟨hpr, hys⟩ := ih (by omega)
      have hmr : bits % 2 ^ r = 2 ^ r - 1 :=
        mod_pow_two_sub_one (fun k hk ↦ h_lt k (by omega)) r le_rfl
      have hbit_r : ((bits - (2 ^ r - 1)) / 2 ^ r) % 2 = 1 := by
        have hb := Nat.div_add_mod bits (2 ^ r)
        rw [hmr] at hb
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
        have hsub' : bits - (2 ^ r - 1) = 2 ^ r * (bits / 2 ^ r) := by omega
        rw [hsub', Nat.mul_div_right _ (by positivity)]
        exact h_lt r (by omega)
      have hstep := (counterPhase_step_to_pos hpr (by omega) (by omega)).2 hbit_r (by omega)
      have hpow_sub : bits - (2 ^ r - 1) - 2 ^ r = bits - (2 ^ (r + 1) - 1) := by
        have hle : 2 ^ r - 1 ≤ bits := hmr ▸ Nat.mod_le bits (2 ^ r)
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
        rw [pow_succ]
        omega
      rw [show r + 1 - 1 = r from rfl, hpow_sub] at hstep
      refine ⟨hstep, fun s hs ↦ ?_⟩
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact hys s (by omega)
      · exact ⟨(hstep.2.2.2.2.2.1 0 (by omega)).1, (hstep.2.2.2.2.2.1 0 (by omega)).2.1⟩
  obtain ⟨hm_phase, hm_ys⟩ := hmid m le_rfl
  have hmod_m : bits % 2 ^ m = 2 ^ m - 1 := mod_pow_two_sub_one h_lt m le_rfl
  have hbit_m : ((bits - (2 ^ m - 1)) / 2 ^ m) % 2 = 0 := by
    have hb := Nat.div_add_mod bits (2 ^ m)
    rw [hmod_m] at hb
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hsub' : bits - (2 ^ m - 1) = 2 ^ m * (bits / 2 ^ m) := by omega
    rw [hsub', Nat.mul_div_right _ (by positivity)]
    exact h_eq
  have hm1_phase := (counterPhase_step_to_pos hm_phase (by omega) (by omega)).1 hbit_m
  have hadd1 : bits - (2 ^ m - 1) + 2 ^ m = bits + 1 := by
    have hle_m : 2 ^ m - 1 ≤ bits := hmod_m ▸ Nat.mod_le bits (2 ^ m)
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega
  rw [show m + 1 - 1 = m by omega, hadd1] at hm1_phase
  have hm2_phase := counterPhase_step_to_zero hm1_phase rfl
  refine ⟨hm2_phase, fun r hr ↦ ?_⟩
  rcases lt_or_eq_of_le hr with hlt1 | rfl
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt1) with hlt2 | rfl
    · exact hm_ys r (Nat.lt_succ_iff.mp hlt2)
    · exact ⟨(hm1_phase.2.2.2.2.2.1 0 (by omega)).1, (hm1_phase.2.2.2.2.2.1 0 (by omega)).2.1⟩
  · exact ⟨(hm2_phase.2.2.2.2.2.1 0 (by omega)).1, (hm2_phase.2.2.2.2.2.1 0 (by omega)).2.1⟩

private def stepsToBit : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepsToBit n + trailOnes n + 2

private lemma fastStepN_add (a b : ℕ) (st : FastState) :
    fastStepN (a + b) st = fastStepN a (fastStepN b st) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, fastStepN_succ, fastStepN_succ, ih]

private lemma stepsToBit_mono {a b : ℕ} (hab : a ≤ b) : stepsToBit a ≤ stepsToBit b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, stepsToBit]
    exact ih.trans (by omega)

private lemma trailOnes_even (k : ℕ) : trailOnes (2 * k) = 0 := by
  rw [trailOnes]; simp

private lemma trailOnes_odd (k : ℕ) : trailOnes (2 * k + 1) = 1 + trailOnes k := by
  rw [trailOnes]
  simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

private lemma stepsToBit_even (k : ℕ) : stepsToBit (2 * k) = stepsToBit k + 3 * k := by
  induction k with
  | zero => simp [stepsToBit]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, stepsToBit, stepsToBit, ih,
      trailOnes_odd, trailOnes_even, stepsToBit]
    omega

private lemma stepsToBit_odd (k : ℕ) : stepsToBit (2 * k + 1) = stepsToBit k + 3 * k + 2 := by
  rw [stepsToBit, stepsToBit_even, trailOnes_even]

private lemma stepsToBit_pow_two_sub_one (m : ℕ) :
    stepsToBit (2 ^ m - 1) = 3 * 2 ^ m - m - 3 := by
  induction m with
  | zero => simp [stepsToBit]
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hge : m + 3 ≤ 3 * 2 ^ m := by
      clear ih hpow
      induction m with
      | zero => omega
      | succ k ihk =>
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        rw [pow_succ]; omega
    rw [show 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 by rw [pow_succ]; omega,
      stepsToBit_odd, ih, pow_succ]
    set x := 2 ^ m
    omega

private lemma counterPhase_run {bits d : ℕ} (hbd : bits + d ≤ 32767) {st : FastState}
    (h0 : CounterPhase 0 1 bits st) :
    CounterPhase 0 1 (bits + d) (fastStepN (stepsToBit (bits + d) - stepsToBit bits) st) ∧
      ∀ r ≤ stepsToBit (bits + d) - stepsToBit bits,
        (fastGet (fastStepN r st) 0).ys = 4018 ∧
        (fastGet (fastStepN r st) 0).zs = 78 := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self]
    refine ⟨h0, fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    exact ⟨(h0.2.2.2.2.2.1 0 (by omega)).1, (h0.2.2.2.2.2.1 0 (by omega)).2.1⟩
  | succ d ih =>
    obtain ⟨hcur, hprev⟩ := ih (by omega)
    have hmono : stepsToBit bits ≤ stepsToBit (bits + d) :=
      stepsToBit_mono (Nat.le_add_right bits d)
    have hstep := cycle_bits_step (by omega : bits + d < 32767) hcur
    have hdiff : stepsToBit (bits + (d + 1)) - stepsToBit bits =
        (trailOnes (bits + d) + 2) + (stepsToBit (bits + d) - stepsToBit bits) := by
      rw [← Nat.add_assoc, stepsToBit]
      omega
    rw [hdiff, fastStepN_add]
    refine ⟨by simpa [Nat.add_assoc] using hstep.1, fun r hr ↦ ?_⟩
    rcases le_or_gt r (stepsToBit (bits + d) - stepsToBit bits) with hle | hgt
    · exact hprev r hle
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hgt))
      have hq' : r = q + (stepsToBit (bits + d) - stepsToBit bits) := by omega
      rw [hq', fastStepN_add]
      exact hstep.2 q (by omega)

private lemma counterPhase_state57 : CounterPhase 0 1 7 state57 := by
  refine ⟨by omega, by omega, by omega, fun _ ↦ rfl, fun h ↦ by omega, ?_, ?_,
    rfl, rfl, rfl, ?_, ?_⟩
  · have hdec : ∀ j : Fin 35,
        (fastGet state57 j.1).ys = 4018 ∧ (fastGet state57 j.1).zs = 78 ∧
        4 ≤ (fastGet state57 j.1).subCnt ∧ (fastGet state57 j.1).bcast = false := by decide
    intro j hj; exact hdec ⟨j, hj⟩
  · have hdec : ∀ j : Fin 34,
        (fastGet state57 j.1).yBuf = 0 ∧ (fastGet state57 j.1).zBuf = 0 := by decide
    intro j hj; exact hdec ⟨j, hj⟩
  · have hdec : ∀ i : Fin 35, i.1 ≠ 0 → (fastGet state57 i.1).outMass = none := by decide
    intro i hi hne; exact hdec ⟨i, hi⟩ hne
  · have hdec : ∀ i : Fin 16, 1 ≤ i.1 →
        (fastGet state57 i.1).rrPtr = (7 / 2 ^ (i.1 - 1)) % 2 := by decide
    intro i hi1 hi15; exact hdec ⟨i, by omega⟩ hi1

end BinaryCounterPhase

/-- **Counterexample refuting the polynomial upper bound of Theorem 1 (`\label{PROP1_max}`,
`main.tex:663-667`)**: on the 35-node, 51-arc loopless strongly connected digraph
(`maxOutDegree = 2`, `Vp = {j | 2 ≤ j}`, `Vc = {0}`, `Vn = {1}`), Algorithm 1 has valid private
substates (`IsValidAssignment`), yet fails to reach consensus at every step
`k ≤ 1 + D.maxOutDegree + n^2 + (n - 1) * m^2 = 89662` (requiring `98377` steps due to a 15-bit
round-robin binary counter). -/
theorem theorem1_poly_bound_counterexample :
    ∃ (D : Digraph (Fin 35)) (outOrder : OutOrder D) (Vp Vc : Set (Fin 35))
      (yInit : Fin 35 → ℤ) (uy : Fin 35 → ℕ → ℤ) (uz : Fin 35 → ℕ → ℕ),
      2 ≤ Fintype.card (Fin 35) ∧ D.IsLoopless ∧ D.IsStronglyConnected ∧
        Disjoint Vp Vc ∧ Vp.Nonempty ∧ Vc.Nonempty ∧ (Set.univ \ (Vp ∪ Vc)).Nonempty ∧
        IsValidAssignment D.maxOutDegree Vp yInit uy uz ∧
        ∀ k ≤ 1 + D.maxOutDegree + (Fintype.card (Fin 35)) ^ 2 +
            (Fintype.card (Fin 35) - 1) * D.arcCount ^ 2,
          ¬ HasReachedConsensus (algoExec D outOrder uy uz k) yInit := by
  have hDisj : Disjoint counterVp counterVc := by
    rw [Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    simp only [mem_counterVp, mem_counterVc] at hx1 hx2
    rw [hx2] at hx1
    exact absurd hx1 (by decide)
  have hBound : 1 + counterDigraph.maxOutDegree + (Fintype.card (Fin 35)) ^ 2 +
      (Fintype.card (Fin 35) - 1) * counterDigraph.arcCount ^ 2 = 89662 := by
    rw [counterDigraph_maxOutDegree, counterDigraph_arcCount, Fintype.card_fin]
    norm_num
  refine ⟨counterDigraph, counterOutOrder, counterVp, counterVc, counterYInit, counterUy,
    counterUz, by decide, counterDigraph_isLoopless, counterDigraph_isStronglyConnected,
    hDisj, ⟨2, by simp [mem_counterVp]⟩, ⟨0, by simp [mem_counterVc]⟩,
    ⟨1, by simp [mem_counterVp, mem_counterVc]⟩, counter_isValidAssignment, fun k hk hReach ↦ ?_⟩
  rw [hBound] at hk
  have hq := hReach
  rw [hasReachedConsensus_def] at hq
  replace hq := hq 0
  rw [AlgoState.qs_def, ← toAlgoState_fastExec k] at hq
  have hys0 : (toAlgoState (fastExec k)).ys 0 = (fastGet (fastExec k) 0).ys := rfl
  have hzs0 : (toAlgoState (fastExec k)).zs 0 = (fastGet (fastExec k) 0).zs := rfl
  rw [hys0, hzs0] at hq
  have hsum : (∑ l : Fin 35, (counterYInit l : ℚ)) = 1000 := by
    have hsum_int : (∑ l : Fin 35, counterYInit l) = 1000 := by decide
    exact_mod_cast hsum_int
  rw [hsum, Fintype.card_fin] at hq
  have hne : (fastGet (fastExec k) 0).ys * 35 ≠ (fastGet (fastExec k) 0).zs * 1000 := by
    rcases le_or_gt k 57 with hle | hgt
    · exact fastExec_not_cons_le_57 k hle
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 57 ≤ k)
      have h7 : stepsToBit 7 = 18 := by
        simpa using stepsToBit_pow_two_sub_one 3
      have h15 : stepsToBit 32767 = 98286 := by
        simpa using stepsToBit_pow_two_sub_one 15
      have hr_le : r ≤ stepsToBit (7 + 32760) - stepsToBit 7 := by
        rw [show (7 + 32760 : ℕ) = 32767 by rfl, h15, h7]
        omega
      obtain ⟨_, hrun⟩ := counterPhase_run (bits := 7) (d := 32760) (by omega)
        counterPhase_state57
      have hpair := hrun r hr_le
      rw [fastExec_add, fastExec_57]
      rw [hpair.1, hpair.2]
      omega
  have hzs_pos : (fastGet (fastExec k) 0).zs ≠ 0 := by
    intro hz0
    rw [hz0, Nat.cast_zero, div_zero] at hq
    norm_num at hq
  have hq_int : (fastGet (fastExec k) 0).ys * 35 = (fastGet (fastExec k) 0).zs * 1000 := by
    have hz_ne : ((fastGet (fastExec k) 0).zs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hzs_pos
    field_simp [hz_ne] at hq
    norm_num at hq
    exact_mod_cast hq
  exact hne hq_int

end Papers.arxiv_2207_08244
