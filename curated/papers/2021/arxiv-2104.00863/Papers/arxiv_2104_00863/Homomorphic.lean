module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Derbeko, Shlomi Dolev, "PolyDNN:
   Polynomial Representation of NN for Communication-less SMPC Inference", arXiv:2104.00863,
   https://arxiv.org/abs/2104.00863. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2104_00863.CommLessMPC
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7: Fully Homomorphic Encryption Evaluation, Blind Multiplexer & Witnesses

This module formalizes Section 7 (`\label{sec:FHA}`, `main.tex:359-373`) of Philip Derbeko and
Shlomi Dolev, *"PolyDNN: Polynomial Representation of NN for Communication-less SMPC Inference"*
(`arXiv:2104.00863`), and provides concrete non-degenerate witnesses on genuine intended-domain
objects for the main constructions across Sections 3–7.

## Main definitions

* `Papers.arxiv_2104_00863.PolyNet.mapHom`: image of a `PolyNet` under a ring homomorphism
  `dec : C →+* R` (exact decryption of encrypted weights, biases, and activation coefficients).
* `Papers.arxiv_2104_00863.blindMux`: arithmetic blind selector `b * r₁ + (1 - b) * r₂` choosing
  between two homomorphic neuron results via an encrypted bit `b` (`main.tex:368-370`).
* `Papers.arxiv_2104_00863.boolMuxCircuit`: explicit 3-input Boolean multiplexer circuit over
  `Cslib.Circuits.Boolean.signature` (`main.tex:368-370`).

## Main results

* `Papers.arxiv_2104_00863.dec_eval_polyNet` and `dec_eval_polyRealize`: ring-homomorphic
  decryption commutes with both nested and expanded polynomial network evaluation
  (`main.tex:361-365`).
* `Papers.arxiv_2104_00863.dec_eval_encrypted_zero_weights`: encrypted zero edge weights
  realize an unrevealed sparse subnetwork (`main.tex:363`).
* `Papers.arxiv_2104_00863.dec_blindMux_one`, `dec_blindMux_zero`, `boolMuxCircuit_eval`, and
  `fhe_blindMux_correct`: exact correctness of both the arithmetic blind selector and the
  `Cslib.Crypto.Homomorphic.Scheme` Boolean-circuit FHE multiplexer (`main.tex:368-370`).
* `Papers.arxiv_2104_00863.witness_shamir_polyDNN_zmod7`,
  `witness_homomorphic_polyDNN_crt`, and `witness_contNet_relu_sigmoid`: concrete non-degenerate
  intended-domain witnesses confirming joint satisfiability of all hypotheses.
-/

public section

namespace Papers.arxiv_2104_00863

open MvPolynomial
open Cslib.Circuits
open Cslib.Crypto.Homomorphic
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Arithmetic Homomorphic Evaluation of Nested Polynomial Networks (`main.tex:361-365`) -/

section ArithmeticFHE

variable {C R : Type*} [CommRing C] [CommRing R] {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Map a `PolyNet` over ciphertext ring `C` through a decryption ring homomorphism `dec : C →+* R`,
decrypting every weight, bias, and univariate activation polynomial coefficient. -/
noncomputable def PolyNet.mapHom (dec : C →+* R) (encNet : PolyNet C width) : PolyNet R width where
  weight l := Matrix.of fun o j => dec (encNet.weight l o j)
  bias l o := dec (encNet.bias l o)
  act l o := (encNet.act l o).map dec

/-- Decryption commutes with nested layer-by-layer prefix evaluation (`main.tex:361-365`). -/
theorem dec_evalPrefix_polyNet (dec : C →+* R) (encNet : PolyNet C width)
    (encX : Fin (width 0) → C) (l : Fin (L + 1)) (o : Fin (width l)) :
    dec (encNet.evalPrefix encX l o) = (encNet.mapHom dec).evalPrefix (dec ∘ encX) l o := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [PolyNet.evalPrefix_succ, PolyNet.evalPrefix_succ]
    dsimp only
    rw [← Polynomial.eval_map_apply]
    simp only [PolyNet.mapHom, Matrix.of_apply, map_sub, map_sum, map_mul, ih]

/-- **Homomorphic Nested Polynomial Network Correctness (`main.tex:361-365`)**:
evaluating a nested polynomial network on encrypted weights and encrypted inputs and then
decrypting yields the exact plaintext inference of the decrypted network on decrypted inputs. -/
theorem dec_eval_polyNet (dec : C →+* R) (encNet : PolyNet C width)
    (encX : Fin (width 0) → C) (o : Fin (width (Fin.last L))) :
    dec (encNet.eval encX o) = (encNet.mapHom dec).eval (dec ∘ encX) o := by
  rw [encNet.eval_eq_evalPrefix_last, (encNet.mapHom dec).eval_eq_evalPrefix_last]
  exact dec_evalPrefix_polyNet dec encNet encX (Fin.last L) o

/-- Decryption commutes with expanded single-polynomial evaluation (`main.tex:361-365`). -/
theorem dec_eval_polyRealize (dec : C →+* R) (encNet : PolyNet C width)
    (encX : Fin (width 0) → C) (o : Fin (width (Fin.last L))) :
    dec (MvPolynomial.eval encX (encNet.polyRealize o)) =
      MvPolynomial.eval (dec ∘ encX) ((encNet.mapHom dec).polyRealize o) := by
  rw [encNet.eval_polyRealize, (encNet.mapHom dec).eval_polyRealize]
  exact dec_eval_polyNet dec encNet encX o

/-- **Encrypted Zero Weights Realize an Unrevealed Subnetwork (`main.tex:363`)**:
if every edge outside a connectivity mask `conn` carries an encrypted zero weight
(`dec (encNet.weight l o j) = 0`), then decrypting the dense homomorphic network evaluation yields
the exact evaluation of the sparse/masked subnetwork on the decrypted inputs. -/
theorem dec_eval_encrypted_zero_weights (dec : C →+* R) (encNet : PolyNet C width)
    (conn : (l : Fin L) → Fin (width l.succ) → Fin (width l.castSucc) → Prop)
    (hzero : ∀ l o j, ¬ conn l o j → dec (encNet.weight l o j) = 0)
    (encX : Fin (width 0) → C) (o : Fin (width (Fin.last L))) :
    dec (encNet.eval encX o) =
      (encNet.mapHom dec).evalPrefixSparse conn (dec ∘ encX) (Fin.last L) o := by
  rw [dec_eval_polyNet, (encNet.mapHom dec).eval_eq_evalPrefix_last]
  have hmask : (encNet.mapHom dec).maskWeights conn = encNet.mapHom dec :=
    (encNet.mapHom dec).maskWeights_eq_self conn fun l o j h => by
      simpa [PolyNet.mapHom] using hzero l o j h
  have hsparse :=
    congrFun ((encNet.mapHom dec).evalPrefix_maskWeights_eq_sparse conn (dec ∘ encX) (Fin.last L)) o
  rw [hmask] at hsparse
  exact hsparse

/-- Arithmetic blind multiplexer `b * r₁ + (1 - b) * r₂` selecting between two homomorphic neuron
results (`r₁` polynomial activation, `r₂` direct FHE max) using an encrypted bit `b`
(`main.tex:368-370`). -/
def blindMux (b r₁ r₂ : C) : C :=
  b * r₁ + (1 - b) * r₂

/-- When the encrypted selector bit `b` decrypts to `1`, `blindMux b r₁ r₂` decrypts to `dec r₁`
(`main.tex:369-370`). -/
theorem dec_blindMux_one (dec : C →+* R) {b r₁ r₂ : C} (hb : dec b = 1) :
    dec (blindMux b r₁ r₂) = dec r₁ := by
  simp [blindMux, hb]

/-- When the encrypted selector bit `b` decrypts to `0`, `blindMux b r₁ r₂` decrypts to `dec r₂`
(`main.tex:369-370`). -/
theorem dec_blindMux_zero (dec : C →+* R) {b r₁ r₂ : C} (hb : dec b = 0) :
    dec (blindMux b r₁ r₂) = dec r₂ := by
  simp [blindMux, hb]

end ArithmeticFHE

/-! ### Boolean-Circuit FHE Blind Multiplexer (`Cslib.Crypto.Homomorphic.Scheme`) -/

section BooleanFHE

/-- Explicit 4-gate De Morgan Boolean circuit over `Cslib.Circuits.Boolean.signature` with 3 inputs
`(b, r₁, r₂)` computing the blind selector `(b ∧ r₁) ∨ (¬b ∧ r₂) = if b then r₁ else r₂`
(`main.tex:368-370`). -/
def boolMuxProgram : Program Boolean.signature 3 4 :=
  let p0 : Program Boolean.signature 3 0 := .empty
  let g0 : Line Boolean.signature 3 0 := ⟨.not, fun _ => .input 0⟩
  let p1 : Program Boolean.signature 3 1 := p0.gate g0
  let g1 : Line Boolean.signature 3 1 := ⟨.and, ![.input 0, .input 1]⟩
  let p2 : Program Boolean.signature 3 2 := p1.gate g1
  let g2 : Line Boolean.signature 3 2 := ⟨.and, ![.gate 0, .input 2]⟩
  let p3 : Program Boolean.signature 3 3 := p2.gate g2
  let g3 : Line Boolean.signature 3 3 := ⟨.or, ![.gate 1, .gate 2]⟩
  p3.gate g3

/-- 3-input, 1-output Boolean multiplexer circuit selecting between two activation results via an
encrypted control bit (`main.tex:368-370`). -/
def boolMuxCircuit : Circuit Boolean.signature 3 1 where
  size := 4
  program := boolMuxProgram
  outputs := fun _ => .gate 3

/-- `boolMuxCircuit` computes `if b then r₁ else r₂` on every Boolean triple `(b, r₁, r₂)`. -/
theorem boolMuxCircuit_eval (b r₁ r₂ : Bool) :
    boolMuxCircuit.eval Boolean.interpretation (Cslib.BitString.ofList 3 [b, r₁, r₂]) 0 =
      if b then r₁ else r₂ := by
  cases b <;> cases r₁ <;> cases r₂ <;> rfl

/-- **Boolean FHE Blind Multiplexer Correctness (`main.tex:368-370`)**:
for any correct homomorphic encryption scheme `E : Cslib.Crypto.Homomorphic.Scheme` permitting
`boolMuxCircuit` at security parameter `n`, evaluating `boolMuxCircuit` on fresh encryptions of
`(b, r₁, r₂)` decrypts to `r₁` when `b = true` and to `r₂` when `b = false`. -/
theorem fhe_blindMux_correct (E : Scheme) (hcorr : E.Correct) (n : ℕ)
    (hperm : E.permitted n ⟨3, boolMuxCircuit⟩)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (Cslib.ProbComp.eval (E.keyGen n)).support)
    (b r₁ r₂ : Bool) {inputs : List (List Bool)}
    (hfresh : E.FreshInputs n keys.1 [b, r₁, r₂] inputs)
    {c : List Bool}
    (hc : c ∈ (Cslib.ProbComp.eval (E.evaluate n keys.1 ⟨3, boolMuxCircuit⟩ inputs)).support) :
    E.decrypt n keys.2 c = if b then r₁ else r₂ := by
  have hdec := hcorr.decrypt_evaluate n keys hkeys ⟨3, boolMuxCircuit⟩ hperm
    [b, r₁, r₂] inputs rfl hfresh c hc
  rw [hdec]
  exact boolMuxCircuit_eval b r₁ r₂

end BooleanFHE

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete 5-server, threshold-2 (`2 * 2 < 5`) Shamir setup over `ZMod 7` with a non-constant
2-layer quadratic `PolyNet (ZMod 7) ![2, 2, 1]`, witnessing both clear-text 0-round threshold
reconstruction (`polyNet_shamir_correct`) and secret-shared-input 0-round reconstruction
(`polyNet_secretInput_correct`) on a concrete nonzero input. -/
theorem witness_shamir_polyDNN_zmod7 :
    ∃ (params : Shamir.Params (ZMod 7) (Fin 5))
      (net : PolyNet (ZMod 7) (![2, 2, 1] : Fin 3 → ℕ))
      (x : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ZMod 7),
      2 * params.threshold < Fintype.card (Fin 5) ∧
      (∀ k : Fin 2, ∀ o, (net.act k o).natDegree ≤ 2) ∧
      net.eval x ⟨0, by decide⟩ ≠ 0 ∧
      (∀ (r : BoundedExp ((![2, 2, 1] : Fin 3 → ℕ) 0) (2 ^ 2) → Shamir.Randomness params)
          (S : Finset (Fin 5)),
        Shamir.authorized params S →
        Shamir.reconstruct params S
            (fun i : S =>
              MvPolynomial.eval x
                (sharePolyShamir params r
                  (coeffsOfPoly (2 ^ 2) (net.polyRealize ⟨0, by decide⟩)) i.1)) =
          net.eval x ⟨0, by decide⟩) ∧
      (∀ (r_c r_x : BoundedExp ((![2, 2, 1] : Fin 3 → ℕ) 0) (2 ^ 2) → Shamir.Randomness params)
          (r_z : Fin (2 * params.threshold) → ZMod 7),
        Shamir.Polynomial.reconstruct params.point
            (secretInputLocalEval params r_c
              (coeffsOfPoly (2 ^ 2) (net.polyRealize ⟨0, by decide⟩)) r_x x r_z) =
          net.eval x ⟨0, by decide⟩) := by
  let params : Shamir.Params (ZMod 7) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 7)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> revert hij <;> decide
      point_nonzero := by
        intro i
        fin_cases i <;> decide }
  let net : PolyNet (ZMod 7) (![2, 2, 1] : Fin 3 → ℕ) :=
    { weight := fun l => match l with
        | ⟨0, _⟩ => Matrix.of ![![1, 1], ![1, 2]]
        | ⟨1, _⟩ => Matrix.of ![![1, 1]]
      bias := fun _ _ => 0
      act := fun _ _ => Polynomial.X ^ 2 + 1 }
  let x : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ZMod 7 := ![1, 1]
  have h2t : 2 * params.threshold < Fintype.card (Fin 5) := by decide
  have hdeg : ∀ k : Fin 2, ∀ o, (net.act k o).natDegree ≤ 2 := by
    intro k o
    have hpoly : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 7)).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le 2)
      · simp
    exact hpoly
  have hval : net.eval x ⟨0, by decide⟩ = 2 := by
    have h1 : ∀ o : Fin 2,
        net.evalPrefix x (1 : Fin 3) o =
          (net.act 0 o).eval (∑ j : Fin 2, net.weight 0 o j * x j) := by
      intro o
      have hs := congrFun (net.evalPrefix_succ x (0 : Fin 2)) o
      have hz : net.evalPrefix x (0 : Fin 2).castSucc = x := net.evalPrefix_zero x
      have hb : net.bias 0 o = 0 := rfl
      rw [hz, hb, sub_zero] at hs
      exact hs
    have h2 :
        net.eval x ⟨0, by decide⟩ =
          (net.act 1 ⟨0, by decide⟩).eval
            (∑ j : Fin 2, net.weight 1 ⟨0, by decide⟩ j * net.evalPrefix x (1 : Fin 3) j) := by
      have hs := congrFun (net.evalPrefix_succ x (1 : Fin 2)) ⟨0, by decide⟩
      have hb : net.bias 1 ⟨0, by decide⟩ = 0 := rfl
      rw [hb, sub_zero] at hs
      rw [net.eval_eq_evalPrefix_last]
      exact hs
    rw [h2]
    simp only [Fin.sum_univ_two, h1]
    simp only [net, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    decide
  refine ⟨params, net, x, h2t, hdeg, ?_, ?_, ?_⟩
  · rw [hval]; decide
  · intro r S hS
    exact polyNet_shamir_correct params net hdeg ⟨0, by decide⟩ r x hS
  · intro r_c r_x r_z
    exact polyNet_secretInput_correct params h2t net hdeg ⟨0, by decide⟩ r_c r_x x r_z

/-- Concrete non-degenerate arithmetic homomorphic witness using the modular projection
`dec : ZMod 35 →+* ZMod 7` with nonzero encrypted-zero weights (`14 : ZMod 35 ↦ 0 : ZMod 7`) and
nontrivial encrypted selector bits (`8 ↦ 1`, `14 ↦ 0`). -/
theorem witness_homomorphic_polyDNN_crt :
    let dec : ZMod 35 →+* ZMod 7 := ZMod.castHom (show 7 ∣ 35 by norm_num) (ZMod 7)
    (14 : ZMod 35) ≠ 0 ∧ dec 14 = 0 ∧
    (8 : ZMod 35) ≠ 1 ∧ dec 8 = 1 ∧
    dec (blindMux (8 : ZMod 35) 9 10) = dec 9 ∧
    dec (blindMux (14 : ZMod 35) 9 10) = dec 10 := by
  intro dec
  have h14 : dec 14 = 0 := by decide
  have h8 : dec 8 = 1 := by decide
  refine ⟨by decide, h14, by decide, h8, dec_blindMux_one dec h8, dec_blindMux_zero dec h14⟩

/-- Concrete non-degenerate continuous real DNN witness (`ContNet ![2, 2, 1]` with `relu` hidden
activations and `Real.sigmoid` output activation) inhabiting `exists_polyNet_approx_contNet` on
the compact cube `[-1, 1]^2` with tolerance `1 / 10`. -/
theorem witness_contNet_relu_sigmoid :
    ∃ (net : ContNet (![2, 2, 1] : Fin 3 → ℕ))
      (actPoly : (l : Fin 2) → Fin ((![2, 2, 1] : Fin 3 → ℕ) l.succ) → Polynomial ℝ),
      ∀ x : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ, (∀ i, |x i| ≤ 1) →
        |MvPolynomial.eval x
            ((⟨net.weight, net.bias, actPoly⟩ : PolyNet ℝ (![2, 2, 1] : Fin 3 → ℕ)).polyRealize
              ⟨0, by decide⟩) -
          net.eval x ⟨0, by decide⟩| < 1 / 10 := by
  let net : ContNet (![2, 2, 1] : Fin 3 → ℕ) :=
    { weight := fun l => match l with
        | ⟨0, _⟩ => Matrix.of ![![1, -1], ![1, 1]]
        | ⟨1, _⟩ => Matrix.of ![![1, 1]]
      bias := fun _ _ => 0
      act := fun l => match l with
        | ⟨0, _⟩ => ![relu, relu]
        | ⟨1, _⟩ => ![Real.sigmoid]
      continuous_act := fun l j => by
        fin_cases l
        · fin_cases j <;> exact continuous_relu
        · fin_cases j; exact continuous_sigmoid }
  obtain ⟨actPoly, happrox⟩ :=
    exists_polyNet_approx_contNet net 1 (by norm_num) (1 / 10) (by norm_num)
  exact ⟨net, actPoly, fun x hx => happrox x hx ⟨0, by decide⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_00863
