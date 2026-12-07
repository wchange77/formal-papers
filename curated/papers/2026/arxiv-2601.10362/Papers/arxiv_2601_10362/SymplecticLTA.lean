module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Vlad-Florin Dragoi,
   "Generalized Weight Structure of Polar Codes: Selected Template Polynomials",
   arXiv:2601.10362 (v1), https://arxiv.org/abs/2601.10362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10362.MonomialCode
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
/-!
# Symplectic LTA Action, Orbit Disjointness, and Exact Orbit Size for Quadratic+Linear Seeds

Formalizes Proposition 3 (`\label{prop:nested-rank-l-deg-drop-enum}`, Eq. (14)) of
`arXiv:2601.10362v1` for $h = \varnothing$, $\ell \ge 1$, under standard Lean axioms.
-/
public section
namespace Papers.arxiv_2601_10362
open Finset Function InformationTheory TauCeti
open scoped BigOperators Matrix
/-! ### 1. Seed polynomials, collision exponent, and the alternating form -/
section DefinitionsAndAltForm
private abbrev BV (N : ℕ) := Fin N → ZMod 2
private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) (ZMod 2)
private abbrev LTA (N : ℕ) := lowerTriangularAffineSubgroup N
private abbrev PS (N : ℕ) := Finset (Finset (Fin N))
private abbrev Ix (N : ℕ) := Σ k : Fin N, Iio k
private abbrev mE {N : ℕ} := @monomialEval N
private abbrev mTN {N : ℕ} := @monomialToNat N
private noncomputable abbrev lEP (N : ℕ) := ltaEquivParams N
private abbrev sU {N : ℕ} (Q : PS N) : Finset (Fin N) := Q.biUnion id
private abbrev lM {N : ℕ} (τ : LTA N) : Mat N := (aglLinearPartHom τ.1).val
private abbrev tV {N : ℕ} (τ : LTA N) : BV N := aglTranslationVec τ.1
private abbrev qE {N : ℕ} (Q : PS N) (x : BV N) : ZMod 2 := ∑ q ∈ Q, mE q x
private abbrev eV {N : ℕ} (u : Fin N) : BV N := Pi.single u 1
private abbrev act {N : ℕ} (τ : LTA N) (P : BV N → ZMod 2) := aglFuncRep (ZMod 2) N τ.1 P
private lemma z2 : (2 : ZMod 2) = 0 := rfl
private lemma z4 : (4 : ZMod 2) = 0 := rfl
private lemma z2s (z : ZMod 2) : z + z = 0 := by decide +revert
private lemma z2c (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
private lemma z20 {a b : ZMod 2} : a + b = 0 ↔ a = b := by decide +revert
private lemma z23 {a b c : ZMod 2} : a + b + c = 0 ↔ a = b + c := by decide +revert
private lemma eVS {N : ℕ} (u : Fin N) : eV u u = 1 := Pi.single_eq_same u 1
private lemma eVN {N : ℕ} {u v : Fin N} (h : v ≠ u) : eV u v = 0 := Pi.single_eq_of_ne h 1
private lemma ifT {α : Type*} {P} [Decidable P] {x y : α} (h : P) : (if P then x else y) = x :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ifF {α : Type*} {P} [Decidable P] {x y : α} (h : ¬P) : (if P then x else y) = y :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma mPair {N : ℕ} {a b : Fin N} (h : a ≠ b) (x : BV N) : mE {a, b} x = x a * x b := by
  simp only [mE, monomialEval_apply, prod_insert (notMem_singleton.mpr h), prod_singleton]

/-- The quadratic+linear seed polynomial $P(x) = \sum_{q \in Q} \prod_{i \in q} x_i + x_j$. -/
def quadLinearSeedPoly {N : ℕ} (Q : Finset (Finset (Fin N))) (j : Fin N) (x : Fin N → ZMod 2) :
    ZMod 2 := (∑ q ∈ Q, monomialEval q x) + x j
/-- Definitional formula for `quadLinearSeedPoly`. -/
theorem quadLinearSeedPoly_def {N : ℕ} (Q : Finset (Finset (Fin N))) (j : Fin N) :
    quadLinearSeedPoly Q j = fun x : Fin N → ZMod 2 ↦
      (∑ q ∈ Q, monomialEval q x) + x j := by rfl
@[simp, grind =] theorem quadLinearSeedPoly_apply {N : ℕ} (Q : Finset (Finset (Fin N)))
    (j : Fin N) (x : Fin N → ZMod 2) :
    quadLinearSeedPoly Q j x = (∑ q ∈ Q, monomialEval q x) + x j := by rfl
private abbrev qP {N : ℕ} (Q : PS N) (j : Fin N) := quadLinearSeedPoly Q j

/-- Pairwise symplectic collision exponent $\alpha_{q_a, q_b} \in \{0, 1, 2\}$ of two disjoint
quadratic monomials: `2` if nested, `1` if interlaced, `0` otherwise. -/
def symplecticCollisionExp {N : ℕ} (qa qb : Finset (Fin N)) : ℕ :=
  if (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂) ∨
      (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂) then 2
  else if ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂ then 1 else 0
/-- Definitional formula for `symplecticCollisionExp`. -/
theorem symplecticCollisionExp_def {N : ℕ} (qa qb : Finset (Fin N)) :
    symplecticCollisionExp qa qb =
      if (∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∀ v ∈ qb, u₁ < v ∧ v < u₂) ∨
          (∃ v₁ ∈ qb, ∃ v₂ ∈ qb, ∀ u ∈ qa, v₁ < u ∧ u < v₂) then 2
      else if ∃ u₁ ∈ qa, ∃ u₂ ∈ qa, ∃ v ∈ qb, u₁ < v ∧ v < u₂ then 1 else 0 := by rfl
private abbrev sCE {N : ℕ} := @symplecticCollisionExp N

/-- Orbit-size exponent $E(\varnothing; Q; x_j)$ of a quadratic+linear seed `(Q, j)`. -/
def quadLinearExp {N : ℕ} (Q : Finset (Finset (Fin N))) (j : Fin N) : ℕ :=
  2 * Q.card + (∑ q ∈ Q, monomialFreedom q) - (∑ p ∈ Q.offDiag with
    monomialToNat p.1 < monomialToNat p.2, symplecticCollisionExp p.1 p.2) + 1 +
    monomialFreedomAt (Q.biUnion id) j
/-- Definitional formula for `quadLinearExp`. -/
theorem quadLinearExp_def {N : ℕ} (Q : Finset (Finset (Fin N))) (j : Fin N) :
    quadLinearExp Q j = 2 * Q.card + (∑ q ∈ Q, monomialFreedom q) - (∑ p ∈ Q.offDiag with
      monomialToNat p.1 < monomialToNat p.2, symplecticCollisionExp p.1 p.2) + 1 +
      monomialFreedomAt (Q.biUnion id) j := by rfl

/-- The binary alternating bilinear form $B_P(u, v) = P(u + v) + P(u) + P(v) + P(0)$. -/
def altForm {N : ℕ} (P : (Fin N → ZMod 2) → ZMod 2) (u v : Fin N → ZMod 2) : ZMod 2 :=
  P (u + v) + P u + P v + P 0
/-- Definitional formula for `altForm`. -/
theorem altForm_def {N : ℕ} (P : (Fin N → ZMod 2) → ZMod 2) :
    altForm P = fun u v ↦ P (u + v) + P u + P v + P 0 := by rfl
@[simp, grind =] theorem altForm_apply {N : ℕ} (P : (Fin N → ZMod 2) → ZMod 2)
    (u v : Fin N → ZMod 2) : altForm P u v = P (u + v) + P u + P v + P 0 := by rfl

private lemma aAd {N : ℕ} (P₁ P₂ : BV N → ZMod 2) (u v : BV N) : altForm (fun x ↦ P₁ x + P₂ x)
    u v = altForm P₁ u v + altForm P₂ u v := by simp only [altForm_apply]; ring
private lemma aSm {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BV N → ZMod 2) (u v : BV N) :
    altForm (fun x ↦ ∑ i ∈ s, f i x) u v = ∑ i ∈ s, altForm (f i) u v := by
  simp only [altForm_apply, sum_add_distrib]
private lemma aSf {N : ℕ} (P : BV N → ZMod 2) (x : BV N) : altForm P x x = 0 := by
  have h : x + x = 0 := funext fun i ↦ z2s (x i); simp only [altForm_apply, h]; ring_nf; simp [z2]

/-- The alternating form `altForm` vanishes on every affine function `x ↦ (w ⬝ᵥ x) + c`. -/
theorem altForm_affine_eq_zero {N : ℕ} (w : Fin N → ZMod 2) (c : ZMod 2) (u v : Fin N → ZMod 2) :
    altForm (fun x ↦ (w ⬝ᵥ x) + c) u v = 0 := by
  simp only [altForm_apply, dotProduct_add, dotProduct_zero]; ring_nf; simp [z2, z4]
private lemma aPr {N : ℕ} {a b : Fin N} (hab : a ≠ b) (u v : BV N) :
    altForm (mE {a, b}) u v = u a * v b + u b * v a := by
  simp only [altForm_apply, mPair hab, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
  ring_nf; simp [z2]
private lemma aSS {N : ℕ} (Q : PS N) (j : Fin N) (u v : BV N) :
    altForm (qP Q j) u v = ∑ q ∈ Q, altForm (mE q) u v := by
  have h : qP Q j = fun x ↦ (∑ q ∈ Q, mE q x) + ((eV j ⬝ᵥ x) + 0) := by ext x; simp [qP, eV]
  rw [h, aAd, aSm, altForm_affine_eq_zero, add_zero]

/-- The affine transformation `τ ∈ lowerTriangularAffineSubgroup N` pulls back `altForm` on
`quadLinearSeedPoly Q j` via the linear part `A = (aglLinearPartHom τ.1).val`. -/
theorem altForm_aglFuncRep {N : ℕ} {Q : Finset (Finset (Fin N))} (hQ : ∀ q ∈ Q, q.card = 2)
    (j : Fin N) (τ : lowerTriangularAffineSubgroup N) (u v : Fin N → ZMod 2) :
    altForm (aglFuncRep (ZMod 2) N τ.1 (quadLinearSeedPoly Q j)) u v = altForm
      (quadLinearSeedPoly Q j) (u ᵥ* (aglLinearPartHom τ.1).val)
      (v ᵥ* (aglLinearPartHom τ.1).val) := by
  have hL : aglFuncRep (ZMod 2) N τ.1 (quadLinearSeedPoly Q j) = fun x ↦
      (∑ q ∈ Q, mE q (x ᵥ* lM τ + tV τ)) + (((fun i ↦ lM τ i j) ⬝ᵥ x) + tV τ j) := by
    ext x; simp only [aglFuncRep_apply, quadLinearSeedPoly_apply, aglActVec_def, Pi.add_apply,
      Matrix.vecMul, dotProduct]; congr 2; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hL, aAd, aSm, altForm_affine_eq_zero, add_zero, aSS]
  refine sum_congr rfl fun q hq ↦ ?_; rcases card_eq_two.mp (hQ q hq) with ⟨a, b, hab, rfl⟩
  simp only [altForm_apply, mPair hab, Pi.add_apply, Matrix.add_vecMul, Matrix.zero_vecMul]
  ring_nf; simp [z2, z4]

/-- Evaluating `altForm (quadLinearSeedPoly Q j)` on standard basis vectors extracts the quadratic
pairs in `Q`. -/
theorem altForm_quadLinearSeedPoly {N : ℕ} {Q : Finset (Finset (Fin N))}
    (hQ : ∀ q ∈ Q, q.card = 2) (j u v : Fin N) :
    altForm (quadLinearSeedPoly Q j) (Pi.single u 1) (Pi.single v 1) =
      if ∃ q ∈ Q, q = {u, v} ∧ u ≠ v then 1 else 0 := by
  by_cases huv : u = v; · subst huv; rw [aSf, ifF fun ⟨_, _, _, h⟩ ↦ h rfl]
  rw [aSS]; have ht (q) (hq : q ∈ Q) : altForm (mE q) (eV u) (eV v) =
      if q = {u, v} then 1 else 0 := by
    rcases card_eq_two.mp (hQ q hq) with ⟨a, b, hab, rfl⟩
    have hpe : ({a, b} : Finset (Fin N)) = {u, v} ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      simp [Finset.Subset.antisymm_iff, subset_iff]; tauto
    simp only [aPr hab, hpe]; by_cases ha : a = u <;> by_cases hb : b = v <;>
      by_cases ha' : a = v <;> by_cases hb' : b = u <;> simp_all [eV]
  rw [sum_congr rfl ht, sum_ite_eq']; by_cases hm : ({u, v} : Finset (Fin N)) ∈ Q <;>
    [rw [ifT hm, ifT ⟨{u, v}, hm, rfl, huv⟩]; rw [ifF hm, ifF fun ⟨_, h, e, _⟩ ↦ hm (e ▸ h)]]
end DefinitionsAndAltForm
/-! ### 2. Symplectic form invariance and orbit disjointness -/
section OrbitDisjointness
variable {N : ℕ}
private def DP (Q : PS N) : Prop :=
  (∀ q ∈ Q, q.card = 2) ∧ ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Disjoint q₁ q₂
private def UT (A : Mat N) : Prop := (∀ i k : Fin N, k < i → A i k = 0) ∧ ∀ i, A i i = 1
private def sy (Q : PS N) (x y : BV N) : ZMod 2 := ∑ q ∈ Q, altForm (mE q) x y
private def PSy (Q₁ Q₂ : PS N) (A : Mat N) : Prop :=
  ∀ u v, sy Q₁ (A u) (A v) = sy Q₂ (eV u) (eV v)
private lemma linT (τ : LTA N) : UT (lM τ) := mem_lowerTriangularAffineSubgroup_iff.mp τ.2
private lemma dEr {Q : PS N} (hQ : DP Q) (q₀ : Finset (Fin N)) : DP (Q.erase q₀) :=
  ⟨fun _ h ↦ hQ.1 _ (mem_of_mem_erase h),
   fun _ h₁ _ h₂ ↦ hQ.2 _ (mem_of_mem_erase h₁) _ (mem_of_mem_erase h₂)⟩
private lemma inU {Q : PS N} {q : Finset (Fin N)} {x : Fin N} (hq : q ∈ Q) (hx : x ∈ q) :
    x ∈ sU Q := mem_biUnion.mpr ⟨q, hq, hx⟩
private lemma c2 {Q : PS N} (hQ : DP Q) {q} (hq : q ∈ Q) : ∃ a b, a ≠ b ∧ q = {a, b} :=
  card_eq_two.mp (hQ.1 q hq)
private lemma sVM (A : Mat N) (u : Fin N) : eV u ᵥ* A = fun k ↦ A u k := by
  ext k; simp [eV, Matrix.vecMul, dotProduct, Pi.single_apply]
private lemma vME (v : BV N) (A : Mat N) : v ᵥ* A = ∑ i : Fin N, v i • (fun k ↦ A i k) := by
  ext k; simp [Matrix.vecMul, dotProduct]
private lemma sCm (Q : PS N) (x y : BV N) : sy Q x y = sy Q y x :=
  sum_congr rfl fun _ _ ↦ by simp only [altForm_apply, add_comm x y]; ring
private lemma sCg {Q : PS N} {x₁ x₂ y₁ y₂ : BV N} (hx : ∀ k ∈ sU Q, x₁ k = x₂ k)
    (hy : ∀ k ∈ sU Q, y₁ k = y₂ k) : sy Q x₁ y₁ = sy Q x₂ y₂ := sum_congr rfl fun q hq ↦ by
  simp only [altForm_apply, mE, monomialEval_apply, Pi.add_apply]
  have h1 : (∏ k ∈ q, (x₁ k + y₁ k)) = ∏ k ∈ q, (x₂ k + y₂ k) :=
    prod_congr rfl fun k hk ↦ by rw [hx k (inU hq hk), hy k (inU hq hk)]
  have h2 : (∏ k ∈ q, x₁ k) = ∏ k ∈ q, x₂ k := prod_congr rfl fun k hk ↦ hx k (inU hq hk)
  have h3 : (∏ k ∈ q, y₁ k) = ∏ k ∈ q, y₂ k := prod_congr rfl fun k hk ↦ hy k (inU hq hk)
  rw [h1, h2, h3]
private lemma qEC {Q : PS N} {x y : BV N} (h : ∀ k ∈ sU Q, x k = y k) : qE Q x = qE Q y :=
  sum_congr rfl fun _ hq ↦ prod_congr rfl fun k hk ↦ h k (inU hq hk)
private lemma sZ {Q : PS N} {x : BV N} (hx : ∀ k ∈ sU Q, x k = 0) (y : BV N) : sy Q x y = 0 := by
  rw [sCg (x₂ := 0) (y₂ := y) hx fun _ _ ↦ rfl]
  exact sum_eq_zero fun _ _ ↦ by simp only [altForm_apply, zero_add]; ring_nf; simp [z2]
private lemma sAd {Q : PS N} (hQ : ∀ q ∈ Q, q.card = 2) (x₁ x₂ y : BV N) :
    sy Q (x₁ + x₂) y = sy Q x₁ y + sy Q x₂ y := by
  simp only [sy, ← sum_add_distrib]; refine sum_congr rfl fun q hq ↦ ?_
  rcases card_eq_two.mp (hQ q hq) with ⟨a, b, hab, rfl⟩; simp only [aPr hab, Pi.add_apply]; ring
private lemma sSm (Q : PS N) (c : ZMod 2) (x y : BV N) : sy Q (c • x) y = c * sy Q x y := by
  rcases z2c c with rfl | rfl <;> simp [sZ]
private lemma sSu {ι : Type*} (s : Finset ι) {Q : PS N} (hQ : ∀ q ∈ Q, q.card = 2) (f : ι → BV N)
    (y : BV N) : sy Q (∑ i ∈ s, f i) y = ∑ i ∈ s, sy Q (f i) y := by
  simp only [sy]; rw [sum_comm]; refine sum_congr rfl fun q hq ↦ ?_
  rcases card_eq_two.mp (hQ q hq) with ⟨a, b, hab, rfl⟩
  simp only [aPr hab, Finset.sum_apply, sum_mul, sum_add_distrib]
private lemma pU {Q : PS N} (hQ : DP Q) {b : Fin N} (hb : b ∈ sU Q) :
    ∃ a, a ≠ b ∧ {a, b} ∈ Q := by
  rcases mem_biUnion.mp hb with ⟨q, hq, hbq⟩; rcases c2 hQ hq with ⟨x, y, hxy, rfl⟩
  rcases mem_insert.mp hbq with rfl | h
  · exact ⟨y, hxy.symm, by simpa [pair_comm] using hq⟩
  · exact ⟨x, mem_singleton.mp h ▸ hxy, mem_singleton.mp h ▸ hq⟩
private lemma pMx {Q : PS N} (hQ : DP Q) (hQe : Q.Nonempty) :
    ∃ a b, a < b ∧ {a, b} ∈ Q ∧ ∀ k ∈ sU Q, k ≤ b := by
  have hUne : (sU Q).Nonempty :=
    let ⟨q, hq⟩ := hQe; ⟨_, inU hq (card_pos.mp (by rw [hQ.1 q hq]; omega)).choose_spec⟩
  let b := (sU Q).max' hUne; obtain ⟨a, hab, hqab⟩ := pU hQ (max'_mem _ hUne)
  exact ⟨a, b, lt_of_le_of_ne (le_max' _ a (inU hqab (by simp))) hab, hqab, fun k ↦ le_max' _ k⟩
private lemma sEr {Q : PS N} {a b : Fin N} (hab : a ≠ b) (hq : {a, b} ∈ Q) (x y : BV N) :
    sy Q x y = (x a * y b + x b * y a) + sy (Q.erase {a, b}) x y := by
  rw [sy, ← add_sum_erase _ _ hq, aPr hab]; rfl
private lemma sE0 {Q : PS N} {a b : Fin N} (hab : a ≠ b) (hq : {a, b} ∈ Q) {x y : BV N}
    (hx : x a = 0) (hy : y a = 0) : sy (Q.erase {a, b}) x y = sy Q x y := by
  rw [sEr hab hq, hx, hy]; ring
private lemma sIn {Q : PS N} (hQ : DP Q) {a b : Fin N} (hab : a ≠ b) (hqab : {a, b} ∈ Q)
    {x : BV N} (hx : ∀ k ∈ sU Q, x k = eV b k) (y : BV N) : sy Q x y = y a := by
  rw [sCg hx fun _ _ ↦ rfl, sEr hab hqab, eVN hab, eVS, zero_mul, one_mul, zero_add, sy,
    sum_eq_zero fun q hq ↦ ?_, add_zero]; rcases mem_erase.mp hq with ⟨hne, hqQ⟩
  have hbn : b ∉ q := fun h ↦ disjoint_left.mp (hQ.2 q hqQ {a, b} hqab hne) h (by simp)
  rcases c2 hQ hqQ with ⟨c, d, hcd, rfl⟩
  rw [aPr hcd, eVN (by rintro rfl; simp at hbn), eVN (by rintro rfl; simp at hbn)]; ring
private lemma sO {Q : PS N} {u : Fin N} (hu : u ∉ sU Q) (y : BV N) : sy Q (eV u) y = 0 :=
  sZ (fun k hk ↦ by simp [eV, show k ≠ u from fun h ↦ hu (h ▸ hk)]) y
private lemma pOU {Q : PS N} {A : Mat N} (ho : ∀ u ∉ sU Q, ∀ k ∈ sU Q, A u k = 0) :
    PSy Q Q A ↔ ∀ u ∈ sU Q, ∀ v ∈ sU Q, sy Q (A u) (A v) = sy Q (eV u) (eV v) := by
  refine ⟨fun h u _ v _ ↦ h u v, fun h u v ↦ ?_⟩
  by_cases hu : u ∉ sU Q; · rw [sZ (ho u hu), sO hu]
  by_cases hv : v ∉ sU Q; · rw [sCm, sZ (ho v hv), sCm Q (eV u), sO hv]
  exact h u (not_not.mp hu) v (not_not.mp hv)
private lemma uEr {Q : PS N} (hQ : DP Q) {q₀ : Finset (Fin N)} (hq₀ : q₀ ∈ Q) :
    sU (Q.erase q₀) = sU Q \ q₀ := by
  ext k; simp only [sU, mem_biUnion, id_eq, mem_erase, mem_sdiff]
  exact ⟨fun ⟨q, ⟨hne, hq⟩, hkq⟩ ↦ ⟨⟨q, hq, hkq⟩, fun h ↦
    disjoint_left.mp (hQ.2 q hq q₀ hq₀ hne) hkq h⟩,
    fun ⟨⟨q, hq, hkq⟩, hkn⟩ ↦ ⟨q, ⟨fun h ↦ hkn (h ▸ hkq), hq⟩, hkq⟩⟩
private lemma inU' {Q : PS N} (hQ : DP Q) {q₀ : Finset (Fin N)} (hq₀ : q₀ ∈ Q) {k : Fin N} :
    k ∈ sU (Q.erase q₀) ↔ k ∈ sU Q ∧ k ∉ q₀ := by rw [uEr hQ hq₀, mem_sdiff]
private lemma neAB {Q : PS N} (hQ : DP Q) (a b : Fin N) (hq : {a, b} ∈ Q) {u : Fin N}
    (hu : u ∈ sU (Q.erase {a, b})) : u ≠ a ∧ u ≠ b := by simpa using ((inU' hQ hq).mp hu).2
private lemma sBE {Q : PS N} (hQ : DP Q) {A : Mat N} (hA : UT A) {a b : Fin N} (hab : a ≠ b)
    (hqab : {a, b} ∈ Q) (hb : ∀ k ∈ sU Q, k ≤ b) (u : Fin N) : sy Q (A b) (A u) = A u a :=
  sIn hQ hab hqab (fun k hk ↦ by by_cases hkb : k = b <;>
    [rw [hkb, hA.2 b, eVS]; rw [eVN hkb, hA.1 b k (lt_of_le_of_ne (hb k hk) hkb)]]) (A u)
private lemma pCA {Q₁ Q₂ : PS N} (hQ₁ : DP Q₁) (hQ₂ : DP Q₂) {A : Mat N} (hA : UT A)
    {a b a₂ : Fin N} (hab : a ≠ b) (hq₁ : {a, b} ∈ Q₁) (ha₂b : a₂ ≠ b) (hq₂ : {a₂, b} ∈ Q₂)
    (hb : ∀ k ∈ sU Q₁, k ≤ b) (hP : PSy Q₁ Q₂ A) : a = a₂ ∧ ∀ u, u ≠ a → A u a = 0 := by
  have hc (u) : A u a = if u = a₂ then 1 else 0 := by
    have h1 := hP b u; rw [sBE hQ₁ hA hab hq₁ hb u, sIn hQ₂ ha₂b hq₂ (fun _ _ ↦ rfl)] at h1
    rw [h1]; by_cases hu : u = a₂ <;> simp [eV, hu]
  have ha : a = a₂ := by have h1 := hc a; rw [hA.2 a] at h1; by_contra h; simp [h] at h1
  exact ⟨ha, fun u hu ↦ by rw [hc u, ifF fun h ↦ absurd (ha ▸ h) hu]⟩
private def zR (a : Fin N) (A : Mat N) : Mat N :=
  fun i k ↦ if i = a then (if i = k then 1 else 0) else A i k

private lemma eqPS : ∀ n : ℕ, ∀ {Q₁ Q₂ : PS N} {A : Mat N}, Q₁.card = n → DP Q₁ → DP Q₂ → UT A →
    PSy Q₁ Q₂ A → Q₁ = Q₂ ∧ (∀ u ∉ sU Q₁, ∀ k ∈ sU Q₁, A u k = 0)
  | 0, Q₁, Q₂, _, hc, _, hQ₂, _, hP => by
    obtain rfl : Q₁ = ∅ := card_eq_zero.mp hc; obtain rfl : Q₂ = ∅ := by_contra fun hne ↦ by
      obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne; rcases c2 hQ₂ hq with ⟨c, d, hcd, rfl⟩
      have h := hP d c; rw [sy, sum_empty, sIn hQ₂ hcd hq (fun _ _ ↦ rfl), eVS] at h
      exact zero_ne_one h
    exact ⟨rfl, fun _ _ k hk ↦ by simp at hk⟩
  | n + 1, Q₁, Q₂, A, hc, hQ₁, hQ₂, hA, hP => by
    obtain ⟨a, b, hab_lt, hq₁, hb₁⟩ := pMx hQ₁ (card_pos.mp (by omega))
    have hab := hab_lt.ne; have hQ₂_ne : Q₂.Nonempty := by_contra fun h ↦ by
      rw [not_nonempty_iff_eq_empty.mp h] at hP; have h01 := hP b a
      rw [sBE hQ₁ hA hab hq₁ hb₁ a, hA.2 a, sy, sum_empty] at h01; exact one_ne_zero h01
    obtain ⟨a₂, b₂, ha₂b₂, hq₂', hb₂⟩ := pMx hQ₂ hQ₂_ne; have hb_eq : b = b₂ := by
      rcases lt_trichotomy b b₂ with hlt | heq | hgt
      · have h0 := hP b₂ a₂; rw [sZ (fun k hk ↦ hA.1 b₂ k (lt_of_le_of_lt (hb₁ k hk) hlt)),
          sIn hQ₂ ha₂b₂.ne hq₂' (fun _ _ ↦ rfl), eVS] at h0; exact absurd h0 zero_ne_one
      · exact heq
      · have h0 := hP b a; rw [sBE hQ₁ hA hab hq₁ hb₁ a, hA.2 a,
          sO (fun h ↦ absurd (hb₂ b h) (not_le_of_gt hgt))] at h0; exact absurd h0 one_ne_zero
    have hq₂ : {a₂, b} ∈ Q₂ := hb_eq ▸ hq₂'
    obtain ⟨ha_eq, ha0⟩ := pCA hQ₁ hQ₂ hA hab hq₁ (hb_eq ▸ ha₂b₂.ne) hq₂ hb₁ hP
    subst ha_eq; let Q₁' := Q₁.erase {a, b}; let Q₂' := Q₂.erase {a, b}
    have hP' : PSy Q₁' Q₂' (zR a A) := fun u v ↦ by
      have hz0 {w} (hw : w = a ∨ w = b) (z) : sy Q₁' (zR a A w) z = 0 ∧ sy Q₂' (eV w) z = 0 :=
        ⟨sZ (fun k hk ↦ by have hne := neAB hQ₁ a b hq₁ hk; rcases hw with hwa | hwb <;>
          [simp [zR, hwa, hne.1.symm]; simp [zR, hwb, hab.symm,
            hA.1 b k (lt_of_le_of_ne (hb₁ k ((inU' hQ₁ hq₁).mp hk).1) hne.2)]]) _,
         sO (fun h ↦ ((inU' hQ₂ hq₂).mp h).2 (by rcases hw with rfl | rfl <;> simp)) _⟩
      by_cases hu : u = a ∨ u = b; · rw [(hz0 hu _).1, (hz0 hu _).2]
      by_cases hv : v = a ∨ v = b; · rw [sCm, (hz0 hv _).1, sCm Q₂', (hz0 hv _).2]
      push Not at hu hv; have hz (z) (hza : z ≠ a) : zR a A z = A z := by ext k; simp [zR, hza]
      rw [hz u hu.1, hz v hv.1, sE0 hab hq₁ (ha0 u hu.1) (ha0 v hv.1),
        sE0 hab hq₂ (eVN hu.1.symm) (eVN hv.1.symm), hP]
    obtain ⟨hQ_eq', h_out'⟩ := eqPS n (by have := card_erase_add_one hq₁; omega) (dEr hQ₁ _)
      (dEr hQ₂ _) ⟨fun i k hki ↦ by rcases eq_or_ne i a with rfl | h <;> simp [zR, *, hki.ne',
        hA.1 i k hki], fun i ↦ by rcases eq_or_ne i a with rfl | h <;> simp [zR, *, hA.2 i]⟩ hP'
    have hQ_eq : Q₁ = Q₂ := by rw [← insert_erase hq₁, ← insert_erase hq₂, hQ_eq']
    refine ⟨hQ_eq, fun u hu k hk ↦ ?_⟩; have hua : u ≠ a := fun h ↦ hu (h ▸ inU hq₁ (by simp))
    have hu' : u ∉ sU Q₁' := fun h ↦ hu ((inU' hQ₁ hq₁).mp h).1
    by_cases hka : k = a; · exact hka ▸ ha0 u hua
    by_cases hkb : k = b
    · have h0 := hP u a; have hr0 : sy Q₁' (A u) (A a) = 0 :=
        sZ (fun w hw ↦ by simpa [zR, hua] using h_out' u hu' w hw) _
      rw [sO (hQ_eq ▸ hu), sEr hab hq₁, hr0, add_zero, ha0 u hua, hA.2 a] at h0
      simpa [hkb] using h0
    · simpa [zR, hua] using h_out' u hu' k ((inU' hQ₁ hq₁).mpr ⟨hk, by simp [hka, hkb]⟩)
private lemma pRep {Q₁ Q₂ : PS N} (hQ₁ : ∀ q ∈ Q₁, q.card = 2) (j₁ j₂ : Fin N) {τ : LTA N}
    (hτ : act τ (qP Q₁ j₁) = qP Q₂ j₂) : PSy Q₁ Q₂ (lM τ) := fun u v ↦ by
  have h := congrArg (fun P ↦ altForm P (eV u) (eV v)) hτ
  rwa [altForm_aglFuncRep hQ₁ j₁ τ, sVM, sVM, aSS, aSS] at h
private lemma sVM2 {Q : PS N} (hQ : ∀ q ∈ Q, q.card = 2) {A : Mat N}
    (hP : PSy Q Q fun i k ↦ A i k) (u v : BV N) : sy Q (u ᵥ* A) (v ᵥ* A) = sy Q u v := by
  have hs (z : BV N) : z = ∑ i : Fin N, z i • eV i := by ext k; simp [eV, Pi.single_apply]
  rw [vME u A, vME v A, sSu _ hQ]; conv_rhs => rw [hs u, hs v, sSu _ hQ]
  refine sum_congr rfl fun i _ ↦ ?_; rw [sSm, sSm]; rcases z2c (u i) with h | h; · simp [h]
  · simp only [h, one_mul]; rw [sCm, sSu _ hQ, sCm Q (eV i), sSu _ hQ]
    exact sum_congr rfl fun k _ ↦ by rw [sSm, sSm, sCm Q (fun m ↦ A k m), sCm Q (eV k), hP i k]
private lemma rAdd {Q : PS N} (hQ : DP Q) (j₁ j₂ : Fin N) (τ : LTA N) (hP : PSy Q Q (lM τ))
    (x : BV N) : act τ (qP Q j₁) x + qP Q j₂ x = (∑ u, (qE Q (lM τ u) + sy Q (lM τ u) (tV τ) +
      lM τ u j₁ + (if u = j₂ then 1 else 0)) * x u) + (qE Q (tV τ) + tV τ j₁) := by
  let A := lM τ; let eps := tV τ; let D : BV N → ZMod 2 := fun z ↦ qE Q (z ᵥ* A) + qE Q z
  have hQ0 : qE Q 0 = 0 := sum_eq_zero fun q hq ↦ by rcases c2 hQ hq with ⟨_, _, _, rfl⟩; simp
  have hD0 : D 0 = 0 := by simp [D, hQ0, Matrix.zero_vecMul]
  have hDadd (u v) : D (u + v) = D u + D v := by
    have ha : altForm D u v = sy Q (u ᵥ* A) (v ᵥ* A) + sy Q u v := by
      simp only [D, altForm_apply, qE, sy, Matrix.add_vecMul, Matrix.zero_vecMul, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hb := ha.trans (by rw [sVM2 hQ.1 hP, z2s]); rw [altForm_apply, hD0, add_zero] at hb
    exact z23.mp hb
  have hDe : D x = ∑ u, qE Q (A u) * x u := by
    let g : BV N →+ ZMod 2 := ⟨⟨D, hD0⟩, hDadd⟩
    have hx : x = ∑ i, x i • eV i := by ext k; simp [eV, Pi.single_apply]
    nth_rw 1 [hx]; change g _ = _; rw [map_sum]; refine sum_congr rfl fun u _ ↦ ?_
    rcases z2c (x u) with h | h; · simp [h, g, hD0]
    · have h0 : qE Q (eV u) = 0 := sum_eq_zero fun q hq ↦ by
        rcases c2 hQ hq with ⟨a, b, hab, rfl⟩; rw [mPair hab]
        rcases eq_or_ne a u with rfl | h <;> simp [eV, *, hab.symm]
      change D (x u • eV u) = _; simp only [h, one_smul, mul_one, D]; rw [sVM, h0, add_zero]
  have hQe : qE Q (x ᵥ* A + eps) = qE Q (x ᵥ* A) + sy Q (x ᵥ* A) eps + qE Q eps := by
    simp only [qE, sy, ← sum_add_distrib]; refine sum_congr rfl fun q hq ↦ ?_
    rcases c2 hQ hq with ⟨a, b, hab, rfl⟩; simp only [aPr hab, mPair hab, Pi.add_apply]; ring
  have hre : act τ (qP Q j₁) x + qP Q j₂ x =
      (D x + sy Q (x ᵥ* A) eps + (x ᵥ* A) j₁ + x j₂) + (qE Q eps + eps j₁) := by
    simp only [act, aglFuncRep_apply, qP, quadLinearSeedPoly_apply, aglActVec_def,
      Pi.add_apply, D]; change qE Q (x ᵥ* A + eps) + ((x ᵥ* A) j₁ + eps j₁) + (qE Q x + x j₂) = _
    rw [hQe]; ring
  have hs : sy Q (x ᵥ* A) eps = ∑ u, sy Q (A u) eps * x u := by
    rw [vME x A, sSu _ hQ.1]; exact sum_congr rfl fun u _ ↦ by rw [sSm, mul_comm]
  rw [hre, hDe, hs, show (x ᵥ* A) j₁ = ∑ u, A u j₁ * x u from by
      simp [Matrix.vecMul, dotProduct, mul_comm], show x j₂ = ∑ u, (if u = j₂ then (1 : ZMod 2)
      else 0) * x u from by simp [eq_comm]]; simp only [← sum_add_distrib]
  congr 1; exact sum_congr rfl fun u _ ↦ by ring
private lemma rIff {Q : PS N} (hQ : DP Q) {j₁ j₂ : Fin N} (hj₁ : ∀ q ∈ Q, j₁ ∉ q) (τ : LTA N) :
    act τ (qP Q j₁) = qP Q j₂ ↔ j₁ = j₂ ∧ PSy Q Q (lM τ) ∧
      (∀ u ∈ Iio j₁, u ∉ sU Q → lM τ u j₁ = 0) ∧
      (∀ u ∈ sU Q, sy Q (lM τ u) (tV τ) = qE Q (lM τ u) + if u < j₁ then lM τ u j₁ else 0) ∧
      tV τ j₁ = qE Q (tV τ) := by
  have hA := linT τ; have hj₁U : j₁ ∉ sU Q := by simpa [sU] using hj₁
  have hout (ho : ∀ u ∉ sU Q, ∀ k ∈ sU Q, lM τ u k = 0) {u} (hu : u ∉ sU Q) :
      qE Q (lM τ u) = 0 ∧ sy Q (lM τ u) (tV τ) = 0 :=
    ⟨sum_eq_zero fun q hq ↦ by
      obtain ⟨k, hkq⟩ := card_pos.mp (by rw [hQ.1 q hq]; omega)
      exact prod_eq_zero hkq (ho u hu k (inU hq hkq)), sZ (ho u hu) _⟩
  constructor
  · intro hτ; have hP := pRep hQ.1 j₁ j₂ hτ; have ho := (eqPS Q.card rfl hQ hQ hA hP).2
    have hadd := rAdd hQ j₁ j₂ τ hP
    have hc : qE Q (tV τ) + tV τ j₁ = 0 := by simpa using (hadd 0).symm.trans (by rw [hτ, z2s])
    have hlin (u) :
        qE Q (lM τ u) + sy Q (lM τ u) (tV τ) + lM τ u j₁ + (if u = j₂ then 1 else 0) = 0 := by
      have hu := (hadd (eV u)).symm.trans (by rw [hτ, z2s])
      rw [hc, add_zero, sum_eq_single u] at hu <;> [simpa [eV] using hu;
        exact fun _ _ h ↦ (by simp [eV, h]); exact fun h ↦ absurd (mem_univ u) h]
    have hj_eq : j₁ = j₂ := by
      have h1 := hlin j₁; obtain ⟨h1a, h1b⟩ := hout ho hj₁U
      rw [h1a, h1b, hA.2 j₁] at h1; by_contra h; simp [h] at h1
    refine ⟨hj_eq, hP, fun u hu huU ↦ ?_, fun u huU ↦ ?_, by rw [add_comm] at hc; exact z20.mp hc⟩
    · have h1 := hlin u; obtain ⟨h1a, h1b⟩ := hout ho huU
      rw [h1a, h1b, ifF fun h ↦ absurd h (hj_eq ▸ ne_of_lt (mem_Iio.mp hu))] at h1; simpa using h1
    · have h1 := hlin u; have hne₁ : u ≠ j₁ := fun h ↦ hj₁U (h ▸ huU)
      rw [ifF fun h ↦ absurd h (hj_eq ▸ hne₁), add_zero] at h1; by_cases huj : u < j₁
      · rw [ifT huj]; rw [add_comm (qE Q _)] at h1; exact z23.mp h1
      · rw [ifF huj, add_zero]; rw [hA.1 u j₁ (lt_of_le_of_ne (not_lt.mp huj) hne₁.symm),
          add_zero, add_comm] at h1; exact z20.mp h1
  · rintro ⟨rfl, hP, hjo, hU, hej⟩; have ho := (eqPS Q.card rfl hQ hQ hA hP).2
    ext x; refine z20.mp ?_; rw [rAdd hQ j₁ j₁ τ hP x, hej, z2s, add_zero]
    refine sum_eq_zero fun u _ ↦ ?_; suffices hc : qE Q (lM τ u) + sy Q (lM τ u) (tV τ) +
        lM τ u j₁ + (if u = j₁ then (1 : ZMod 2) else 0) = 0 by rw [hc, zero_mul]
    by_cases huU : u ∈ sU Q
    · have hne : u ≠ j₁ := fun h ↦ hj₁U (h ▸ huU); rw [hU u huU, ifF hne, add_zero]
      by_cases huj : u < j₁; · simp [huj]; ring_nf; simp [z2]
      · rw [ifF huj, hA.1 u j₁ (lt_of_le_of_ne (not_lt.mp huj) hne.symm)]; ring_nf; simp [z2]
    · obtain ⟨hq0, hs0⟩ := hout ho huU; rw [hq0, hs0, zero_add, zero_add]
      rcases lt_trichotomy u j₁ with huj | rfl | hju <;>
        [rw [hjo u (mem_Iio.mpr huj) huU, ifF (ne_of_lt huj), add_zero];
         rw [hA.2 u, ifT rfl, z2s]; rw [hA.1 u j₁ hju, ifF (ne_of_gt hju), add_zero]]
private lemma repMul (σ τ : LTA N) (P : BV N → ZMod 2) : act (σ * τ) P = act σ (act τ P) := by
  rw [act, Subgroup.coe_mul, map_mul]; rfl
private lemma repInv (σ : LTA N) (P : BV N → ZMod 2) : act σ⁻¹ (act σ P) = P := by
  change (aglFuncRep (ZMod 2) N σ⁻¹.1 * aglFuncRep (ZMod 2) N σ.1) P = P
  rw [← map_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, map_one]; rfl

/-- **Theorem 1 (Orbit Disjointness for Quadratic+Linear Seeds)**: if `Q₁, Q₂` are nonempty sets
of pairwise disjoint quadratic monomials, `j₁, j₂` are disjoint from the respective quadratic
supports, and `τ ∈ lowerTriangularAffineSubgroup N` sends `quadLinearSeedPoly Q₁ j₁` to
`quadLinearSeedPoly Q₂ j₂`, then `Q₁ = Q₂ ∧ j₁ = j₂`. -/
theorem disjoint_ltaOrbit_quadLinearSeedPoly {N : ℕ} {Q₁ Q₂ : Finset (Finset (Fin N))}
    {j₁ j₂ : Fin N} (_hQ₁_ne : Q₁.Nonempty) (hQ₁_card : ∀ q ∈ Q₁, q.card = 2)
    (hQ₁_disj : ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₁, q₁ ≠ q₂ → Disjoint q₁ q₂) (hj₁ : ∀ q ∈ Q₁, j₁ ∉ q)
    (_hQ₂_ne : Q₂.Nonempty) (hQ₂_card : ∀ q ∈ Q₂, q.card = 2)
    (hQ₂_disj : ∀ q₁ ∈ Q₂, ∀ q₂ ∈ Q₂, q₁ ≠ q₂ → Disjoint q₁ q₂) (_hj₂ : ∀ q ∈ Q₂, j₂ ∉ q)
    {τ : lowerTriangularAffineSubgroup N}
    (hτ : aglFuncRep (ZMod 2) N τ.1 (quadLinearSeedPoly Q₁ j₁) = quadLinearSeedPoly Q₂ j₂) :
    Q₁ = Q₂ ∧ j₁ = j₂ := by
  obtain ⟨hQ_eq, _⟩ := eqPS Q₁.card rfl ⟨hQ₁_card, hQ₁_disj⟩ ⟨hQ₂_card, hQ₂_disj⟩
    (linT τ) (pRep hQ₁_card j₁ j₂ hτ)
  subst hQ_eq; exact ⟨rfl, ((rIff ⟨hQ₁_card, hQ₁_disj⟩ hj₁ τ).mp hτ).1⟩

/-- Distinct quadratic+linear seeds `(Q₁, j₁) ≠ (Q₂, j₂)` generate disjoint
$\mathrm{LTA}(N, 2)$-orbits. -/
theorem ltaOrbit_quadLinearSeedPoly_disjoint {N : ℕ} {Q₁ Q₂ : Finset (Finset (Fin N))}
    {j₁ j₂ : Fin N} (hQ₁_ne : Q₁.Nonempty) (hQ₁_card : ∀ q ∈ Q₁, q.card = 2)
    (hQ₁_disj : ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₁, q₁ ≠ q₂ → Disjoint q₁ q₂) (hj₁ : ∀ q ∈ Q₁, j₁ ∉ q)
    (hQ₂_ne : Q₂.Nonempty) (hQ₂_card : ∀ q ∈ Q₂, q.card = 2)
    (hQ₂_disj : ∀ q₁ ∈ Q₂, ∀ q₂ ∈ Q₂, q₁ ≠ q₂ → Disjoint q₁ q₂) (hj₂ : ∀ q ∈ Q₂, j₂ ∉ q)
    (hne : Q₁ ≠ Q₂ ∨ j₁ ≠ j₂) :
    Disjoint (ltaOrbit (quadLinearSeedPoly Q₁ j₁)) (ltaOrbit (quadLinearSeedPoly Q₂ j₂)) := by
  rw [disjoint_left]; intro P hP₁ hP₂; rcases mem_ltaOrbit.mp hP₁ with ⟨σ₁, rfl⟩
  rcases mem_ltaOrbit.mp hP₂ with ⟨σ₂, h⟩; have h2 : act σ₂ (qP Q₂ j₂) = act σ₁ (qP Q₁ j₁) := h
  have heq := disjoint_ltaOrbit_quadLinearSeedPoly hQ₁_ne hQ₁_card hQ₁_disj hj₁ hQ₂_ne hQ₂_card
    hQ₂_disj hj₂ (by change act (σ₂⁻¹ * σ₁) _ = _; rw [repMul, ← h2, repInv])
  rcases hne with h | h <;> exact h (by tauto)
end OrbitDisjointness

/-! ### 3. Stabilizer decomposition and exact orbit size -/
section OrbitSize
variable {N : ℕ}
private abbrev BP (N : ℕ) := Ix N → ZMod 2
private abbrev LP (N : ℕ) := BP N × BV N
private abbrev oU {N : ℕ} (U : Finset (Fin N)) (j : Fin N) :=
  (univ : Finset (Fin N)) \ insert j U
private noncomputable def sF (P : BV N → ZMod 2) : Finset (LP N) := by
  classical exact univ.filter fun p ↦ act ((lEP N).symm p) P = P
private lemma inSF {P : BV N → ZMod 2} {p : LP N} : p ∈ sF P ↔ act ((lEP N).symm p) P = P := by
  simp [sF]
private lemma oStab (P : BV N → ZMod 2) :
    (ltaOrbit P).card * (sF P).card = 2 ^ (N + ∑ k : Fin N, k.val) := by
  classical
  let f : LP N → BV N → ZMod 2 := fun p ↦ act ((lEP N).symm p) P
  have hu : (univ : Finset (LP N)).card = 2 ^ (N + ∑ k : Fin N, k.val) := by
    rw [card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_congr (lEP N), lta_card_eq]
  have hs := card_eq_sum_card_fiberwise (s := (univ : Finset (LP N))) (t := ltaOrbit P) (f := f)
    fun p _ ↦ mem_ltaOrbit.mpr ⟨(lEP N).symm p, rfl⟩
  rw [hu] at hs; rw [hs, sum_congr rfl fun Q' hQ' ↦ ?_, sum_const, smul_eq_mul]
  rcases mem_ltaOrbit.mp hQ' with ⟨σ₀, rfl⟩
  refine card_bij (fun p _ ↦ lEP N (σ₀⁻¹ * (lEP N).symm p)) (fun p hp ↦ inSF.mpr (by
      have h := (mem_filter.mp hp).2; dsimp only [f] at h
      rw [Equiv.symm_apply_apply, repMul, h, repInv]))
    (fun _ _ _ _ h ↦ (lEP N).symm.injective (mul_left_cancel ((lEP N).injective h))) fun q hq ↦
    ⟨lEP N (σ₀ * (lEP N).symm q), mem_filter.mpr ⟨mem_univ _, by
      simp only [f, Equiv.symm_apply_apply, repMul, inSF.mp hq]⟩,
      by rw [Equiv.symm_apply_apply, inv_mul_cancel_left, Equiv.apply_symm_apply]⟩
private lemma zTri {Q : PS N} (hQ : DP Q) {A : Mat N} (hA : UT A) (y : BV N)
    (hy : ∀ u, sy Q (A u) y = 0) : ∀ k ∈ sU Q, y k = 0 := by
  have hm : ∀ d : ℕ, ∀ i : Fin N, N - 1 - i.val = d → sy Q (eV i) y = 0 := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro i hi; have hv : (eV i : BV N) = A i + ∑ k ∈ Ioi i, A i k • eV k := by
        ext m; simp only [eV, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]; rcases lt_trichotomy m i with hmi | rfl | him
        · rw [ifF (ne_of_lt hmi), hA.1 i m hmi, zero_add,
            sum_eq_zero fun k hk ↦ by simp [ne_of_lt (lt_trans hmi (mem_Ioi.mp hk))]]
        · rw [ifT rfl, hA.2 m, sum_eq_zero fun k hk ↦ by simp [ne_of_lt (mem_Ioi.mp hk)],
            add_zero]
        · rw [ifF (ne_of_gt him), sum_eq_single m (fun _ _ h ↦ by simp [h.symm])
            (fun h ↦ absurd (mem_Ioi.mpr him) h), ifT rfl, mul_one, z2s]
      rw [hv, sAd hQ.1, sSu _ hQ.1, hy i, zero_add]; exact sum_eq_zero fun k hk ↦ by
        rw [sSm, ih (N - 1 - k.val) (by have := mem_Ioi.mp hk; omega) k rfl, mul_zero]
  intro k hk; obtain ⟨l, hlk, hqlk⟩ := pU hQ hk; rw [← sIn hQ hlk.symm
    (by simpa [pair_comm] using hqlk) (fun _ _ ↦ rfl) y]; exact hm (N - 1 - l.val) l rfl
private def epsMap (Q : PS N) (A : Mat N) (e : sU Q → ZMod 2) (u : sU Q) : ZMod 2 :=
  sy Q (A u.1) (fun k ↦ if hk : k ∈ sU Q then e ⟨k, hk⟩ else 0)
private lemma epsE {Q : PS N} (A : Mat N) (f : BV N) (u : sU Q) :
    epsMap Q A (fun v ↦ f v.1) u = sy Q (A u.1) f := sCg (fun _ _ ↦ rfl) fun _ hk ↦ by simp [hk]
private lemma epsBij {Q : PS N} (hQ : DP Q) {A : Mat N} (hA : UT A)
    (ho : ∀ u ∉ sU Q, ∀ k ∈ sU Q, A u k = 0) : Function.Bijective (epsMap Q A) := by
  refine Finite.injective_iff_bijective.mp fun e₁ e₂ he ↦ ?_
  let d : BV N := fun k ↦ if hk : k ∈ sU Q then e₁ ⟨k, hk⟩ + e₂ ⟨k, hk⟩ else 0
  have hd : d = (fun k ↦ if hk : k ∈ sU Q then e₁ ⟨k, hk⟩ else 0) +
      fun k ↦ if hk : k ∈ sU Q then e₂ ⟨k, hk⟩ else 0 := by ext k; dsimp [d]; split_ifs <;> simp
  have hy (u) : sy Q (A u) d = 0 := by
    by_cases hu : u ∈ sU Q; swap; · exact sZ (ho u hu) d
    rw [hd, sCm, sAd hQ.1, sCm Q _ (A u), sCm Q _ (A u)]; have h := congr_fun he ⟨u, hu⟩
    dsimp only [epsMap] at h; rw [h, z2s]
  ext ⟨k, hk⟩; have h := zTri hQ hA d hy k hk; simp only [d, hk, ↓reduceDIte] at h; exact z20.mp h
private def tM (b : BP N) : Mat N :=
  fun i k ↦ if i = k then 1 else if h : i ∈ Iio k then b ⟨k, ⟨i, h⟩⟩ else 0
private lemma tMT (b : BP N) : UT (tM b) :=
  ⟨fun _ _ h ↦ by simp [tM, h.ne', not_lt_of_gt h], fun _ ↦ by simp [tM]⟩
private lemma tML (b : BP N) {i k : Fin N} (h : i < k) :
    tM b i k = b ⟨k, ⟨i, mem_Iio.mpr h⟩⟩ := by simp [tM, h.ne, mem_Iio.mpr h]
private lemma tME {b₁ b₂ : BP N} {i k : Fin N}
    (h : ∀ hik : i < k, b₁ ⟨k, ⟨i, mem_Iio.mpr hik⟩⟩ = b₂ ⟨k, ⟨i, mem_Iio.mpr hik⟩⟩) :
    tM b₁ i k = tM b₂ i k := by rcases lt_trichotomy i k with hik | rfl | hki <;>
  [rw [tML _ hik, tML _ hik, h hik]; rw [(tMT _).2 i, (tMT _).2 i];
   rw [(tMT _).1 i k hki, (tMT _).1 i k hki]]
private lemma lP (b : BP N) (eps : BV N) : lM ((lEP N).symm (b, eps)) = tM b := by
  ext i k; dsimp only [lM]; rw [lEP, ltaEquivParams_symm_apply, aglLinearPartHom_ltaOfParams]; rfl
private lemma tP (b : BP N) (eps : BV N) : tV ((lEP N).symm (b, eps)) = eps := by
  dsimp only [tV]; rw [lEP, ltaEquivParams_symm_apply, aglTranslationVec_ltaOfParams]
private noncomputable def SB (Q : PS N) : Finset (BP N) := by
  classical
  exact univ.filter fun b ↦ PSy Q Q (tM b) ∧ ∀ p : Ix N, (p.1 ∉ sU Q ∨ p.2.1 ∉ sU Q) → b p = 0
private lemma inSB {Q : PS N} {b : BP N} :
    b ∈ SB Q ↔ PSy Q Q (tM b) ∧ ∀ p : Ix N, (p.1 ∉ sU Q ∨ p.2.1 ∉ sU Q) → b p = 0 := by simp [SB]
private def bR (U : Finset (Fin N)) (b : BP N) : BP N :=
  fun p ↦ if p.1 ∈ U ∧ p.2.1 ∈ U then b p else 0
private lemma tOut {U : Finset (Fin N)} {b : BP N}
    (hb : ∀ p : Ix N, (p.1 ∉ U ∨ p.2.1 ∉ U) → b p = 0) {u k : Fin N} (huk : u ∉ U ∨ k ∉ U)
    (hne : u ≠ k) : tM b u k = 0 := by
  dsimp only [tM]; rw [ifF hne]; split_ifs <;> [exact hb _ huk.symm; rfl]
private lemma hoS' {Q : PS N} {b : BP N} (hb : b ∈ SB Q) : ∀ u ∉ sU Q, ∀ k ∈ sU Q, tM b u k = 0 :=
  fun _ hu _ hk ↦ tOut (inSB.mp hb).2 (Or.inl hu) (fun h ↦ hu (h ▸ hk))
private lemma rMem {Q : PS N} {b : BP N}
    (h : ∀ u ∈ sU Q, ∀ v ∈ sU Q, sy Q (tM b u) (tM b v) = sy Q (eV u) (eV v)) :
    bR (sU Q) b ∈ SB Q := by
  have h0 (p : Ix N) (hp : p.1 ∉ sU Q ∨ p.2.1 ∉ sU Q) : bR (sU Q) b p = 0 :=
    ifF fun h ↦ hp.elim (· h.1) (· h.2)
  refine inSB.mpr ⟨(pOU fun u hu k hk ↦ tOut h0 (Or.inl hu) (fun he ↦ hu (he ▸ hk))).mpr
    fun u hu v hv ↦ ?_, h0⟩
  have hsub (w) (hw : w ∈ sU Q) : ∀ k ∈ sU Q, tM (bR (sU Q) b) w k = tM b w k :=
    fun _ hk ↦ tME fun _ ↦ ifT ⟨hk, hw⟩
  rw [sCg (hsub u hu) (hsub v hv)]; exact h u hu v hv
private lemma rEq {Q : PS N} {b' m : BP N} (hb' : b' ∈ SB Q)
    (hm : ∀ p : Ix N, p.1 ∈ sU Q → p.2.1 ∈ sU Q → m p = b' p) : bR (sU Q) m = b' := by
  ext p; by_cases hp : p.1 ∈ sU Q ∧ p.2.1 ∈ sU Q <;> [exact (ifT hp).trans (hm p hp.1 hp.2);
    exact (ifF hp).trans ((inSB.mp hb').2 p (not_and_or.mp hp)).symm]
private lemma pSt {Q : PS N} (hQ : DP Q) {a b : Fin N} (hab : a < b) (hqab : {a, b} ∈ Q)
    (hb_max : ∀ k ∈ sU Q, k ≤ b) {A : Mat N} (hA : UT A)
    (ho : ∀ u ∉ sU Q, ∀ k ∈ sU Q, A u k = 0) : PSy Q Q A ↔
      (∀ u ∈ sU (Q.erase {a, b}), ∀ v ∈ sU (Q.erase {a, b}),
        sy (Q.erase {a, b}) (A u) (A v) = sy (Q.erase {a, b}) (eV u) (eV v)) ∧
      (∀ u ∈ sU (Q.erase {a, b}), A u a = 0) ∧
      (∀ u ∈ sU (Q.erase {a, b}), A u b = sy (Q.erase {a, b}) (A u) (A a)) := by
  let Q' := Q.erase {a, b}; have hab_ne := ne_of_lt hab
  have hb_not : b ∉ sU Q' := fun h ↦ (neAB hQ a b hqab h).2 rfl
  have hRua (u) (hu : u ∈ sU Q') : sy Q (eV u) (eV a) = 0 := by
    rw [sCm, sIn hQ hab_ne.symm (by simpa [pair_comm] using hqab) (fun _ _ ↦ rfl),
      eVN (fun (h : b = u) ↦ hb_not (h.symm ▸ hu))]
  constructor
  · intro hP; have ha0 := (pCA hQ hQ hA hab_ne hqab hab_ne hqab hb_max hP).2
    refine ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ha0 u (neAB hQ a b hqab hu).1, fun u hu ↦ ?_⟩
    · obtain ⟨hua, _⟩ := neAB hQ a b hqab hu; obtain ⟨hva, _⟩ := neAB hQ a b hqab hv
      rw [sE0 hab_ne hqab (ha0 u hua) (ha0 v hva),
        sE0 hab_ne hqab (eVN hua.symm) (eVN hva.symm), hP]
    · have h0 := hP u a; rw [hRua u hu, sEr hab_ne hqab, ha0 u (neAB hQ a b hqab hu).1,
        hA.2 a, zero_mul, mul_one, zero_add] at h0; exact z20.mp h0
  · rintro ⟨h1, h2, h3⟩; refine (pOU ho).mpr fun u huU v hvU ↦ ?_
    have hua_fn (x) (hx : x ∈ sU Q') : sy Q (A x) (A a) = sy Q (eV x) (eV a) := by
      rw [sEr hab_ne hqab, h2 x hx, hA.2 a, h3 x hx, hRua x hx]; simp [z2s]
    have hbu (y) (hy : y ∈ sU Q) : sy Q (A b) (A y) = sy Q (eV b) (eV y) := by
      rw [sBE hQ hA hab_ne hqab hb_max y, sIn hQ hab_ne hqab (fun _ _ ↦ rfl)]
      by_cases hya : y = a; · rw [hya, hA.2 a, eVS]
      rw [eVN (Ne.symm hya)]; by_cases hyb : y = b; · exact hyb ▸ hA.1 b a hab
      exact h2 y ((inU' hQ hqab).mpr ⟨hy, by simp [hya, hyb]⟩)
    by_cases hub : u = b; · exact hub ▸ hbu v hvU
    by_cases hvb : v = b; · rw [hvb, sCm, sCm Q (eV u)]; exact hbu u huU
    by_cases hua : u = a
    · by_cases hva : v = a; · rw [hua, hva]; simp only [sy, aSf, sum_const_zero]
      rw [hua, sCm, sCm Q (eV a)]; exact hua_fn v ((inU' hQ hqab).mpr ⟨hvU, by simp [hva, hvb]⟩)
    have hu' := (inU' hQ hqab).mpr ⟨huU, by simp [hua, hub]⟩
    by_cases hva : v = a; · rw [hva]; exact hua_fn u hu'
    have hv' := (inU' hQ hqab).mpr ⟨hvU, by simp [hva, hvb]⟩
    rw [← sE0 hab_ne hqab (h2 u hu') (h2 v hv'),
      ← sE0 hab_ne hqab (eVN (Ne.symm hua)) (eVN (Ne.symm hva))]; exact h1 u hu' v hv'

private def mR (a : Fin N) (r : BV N) : BV N := fun k ↦ if k = a then 1 else r k
private def mB (Q' : PS N) (a b : Fin N) (b' : BP N) (r : BV N) : BP N := fun p ↦ if p.2.1 = a
  then r p.1 else if p.1 = b ∧ p.2.1 ∈ sU Q' then sy Q' (tM b' p.2.1) (mR a r) else bR (sU Q') b' p
private lemma cStep {Q : PS N} (hQ : DP Q) {a b : Fin N} (hab : a < b) (hqab : {a, b} ∈ Q)
    (hb_max : ∀ k ∈ sU Q, k ≤ b) : (SB Q).card =
      (SB (Q.erase {a, b})).card * 2 ^ ((sU (Q.erase {a, b})).filter (a < ·)).card * 2 := by
  classical
  let Q' := Q.erase {a, b}; let U' := sU Q'; let F' := U'.filter (a < ·); let K := insert b F'
  have hUs : U' ⊆ sU Q := by dsimp only [U']; rw [uEr hQ hqab]; exact sdiff_subset
  have hbU : b ∈ sU Q := inU hqab (by simp)
  have ha0 : a ∉ U' := fun h ↦ (neAB hQ a b hqab h).1 rfl
  have hb0 : b ∉ U' := fun h ↦ (neAB hQ a b hqab h).2 rfl
  have neA {k} (hk : k ∈ U') : k ≠ a := fun h ↦ ha0 (h ▸ hk)
  have neB {k} (hk : k ∈ U') : k ≠ b := fun h ↦ hb0 (h ▸ hk)
  have hUl (x) (hx : x ∈ U') : x < b := lt_of_le_of_ne (hb_max x (hUs hx)) (neB hx)
  have hKs : K ⊆ sU Q := insert_subset hbU fun _ h ↦ hUs (mem_filter.mp h).1
  have hKl {k} (hk : k ∈ K) : a < k := (mem_insert.mp hk).elim (· ▸ hab) fun h ↦ (mem_filter.mp h).2
  let rv (r : K → ZMod 2) : BV N := fun k ↦ if hk : k ∈ K then r ⟨k, hk⟩ else 0
  let rx (x : BP N) : K → ZMod 2 := fun k ↦ x ⟨k.1, ⟨a, mem_Iio.mpr (hKl k.2)⟩⟩
  have haU : a ∈ sU Q := inU hqab (by simp)
  have hm0 (b' : BP N) (r : K → ZMod 2) (p : Ix N) (hp : p.1 ∉ sU Q ∨ p.2.1 ∉ sU Q) :
      mB Q' a b b' (rv r) p = 0 := by
    dsimp only [mB, bR]; split_ifs with h1 h2 h3
    · simp [rv, show p.1 ∉ K from fun hk ↦ hp.elim (· <| hKs hk) (· <| h1 ▸ haU)]
    · exact False.elim (hp.elim (· <| h2.1 ▸ hbU) (· <| hUs h2.2))
    · exact False.elim (hp.elim (· <| hUs h3.1) (· <| hUs h3.2))
    · rfl
  have hmk (z : BP N) (r : K → ZMod 2) (hz : ∀ k (hk : k ∈ K), z ⟨k, ⟨a, mem_Iio.mpr
      (hKl hk)⟩⟩ = r ⟨k, hk⟩) : ∀ k ∈ U', tM z a k = mR a (rv r) k := fun k hk ↦ by
    simp only [mR, ifF (neA hk)]; rcases lt_or_gt_of_ne (neA hk).symm with hak | hka
    · have hkK : k ∈ K := mem_insert_of_mem (mem_filter.mpr ⟨hk, hak⟩)
      rw [tML z hak]; simp [rv, hkK, hz k hkK]
    · rw [(tMT z).1 a k hka]; dsimp only [rv]
      rw [dite_eq_right fun h ↦ absurd (hKl h) (not_lt.mpr hka.le)]
  have hT : ((SB Q') ×ˢ (univ : Finset (K → ZMod 2))).card = (SB Q').card * 2 ^ F'.card * 2 := by
    have hbF : b ∉ F' := fun h ↦ hb0 (mem_filter.mp h).1
    simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card, K,
      card_insert_of_notMem hbF, pow_succ]; ring
  refine (card_bij' (fun x _ ↦ (bR U' x, rx x)) (fun y _ ↦ mB Q' a b y.1 (rv y.2))
    ?_ ?_ ?_ ?_).trans hT
  · exact fun x hx ↦ mem_product.mpr ⟨rMem ((pSt hQ hab hqab hb_max (tMT x)
      (hoS' hx)).mp (inSB.mp hx).1).1, mem_univ _⟩
  · rintro ⟨b', r⟩ ht; rcases inSB.mp (mem_product.mp ht).1 with ⟨hP', _⟩
    let m := mB Q' a b b' (rv r); have hmr := hmk m r fun k hkK ↦ by simp [m, mB, rv, hkK]
    have hms (u) (hu : u ∈ U') : ∀ k ∈ U', tM m u k = tM b' u k := fun k hk ↦ tME fun _ ↦ by
      dsimp only [m, mB, bR]; rw [ifF (neA hu), ifF (mt And.left (neB hk)), ifT ⟨hk, hu⟩]
    refine inSB.mpr ⟨(pSt hQ hab hqab hb_max (tMT m) fun w hw k hk ↦ tOut (hm0 b' r)
      (Or.inl hw) fun h ↦ hw (h ▸ hk)).mpr ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩,
      hm0 b' r⟩
    · rw [sCg (hms u hu) (hms v hv)]; exact hP' u v
    · rcases lt_or_gt_of_ne (neA hu) with hlt | hgt; swap; · exact (tMT m).1 u a hgt
      rw [tML m hlt]; dsimp only [m, mB, bR]
      rw [ifF (neA hu), ifF (mt And.left hab.ne), ifF (mt And.left ha0)]
    · have hmb : m ⟨b, ⟨u, mem_Iio.mpr (hUl u hu)⟩⟩ = sy Q' (tM b' u) (mR a (rv r)) := by
        dsimp only [m, mB]; rw [ifF (neA hu), ifT ⟨rfl, hu⟩]
      rw [tML m (hUl u hu), hmb]
      exact sCg (fun _ hk ↦ (hms u hu _ hk).symm) fun _ hk ↦ (hmr _ hk).symm
  · intro x hx; have hs := (pSt hQ hab hqab hb_max (tMT x) (hoS' hx)).mp (inSB.mp hx).1
    ext ⟨k, ⟨i, hik⟩⟩; have hlt := mem_Iio.mp hik
    by_cases hU : k ∈ sU Q ∧ i ∈ sU Q; swap
    · rw [hm0 _ _ _ (not_and_or.mp hU), (inSB.mp hx).2 _ (not_and_or.mp hU)]
    rcases hU with ⟨hkU, hiU⟩; have hib : i ≠ b := ne_of_lt (lt_of_lt_of_le hlt (hb_max k hkU))
    by_cases hia : i = a
    · have hkK : k ∈ K := (eq_or_ne k b).elim (· ▸ mem_insert_self _ _) fun hkb ↦
        mem_insert_of_mem (mem_filter.mpr ⟨(inU' hQ hqab).mpr
          ⟨hkU, by simp [(hia ▸ hlt).ne', hkb]⟩, hia ▸ hlt⟩)
      simp [mB, hia, rv, hkK, rx]
    have hi' : i ∈ U' := (inU' hQ hqab).mpr ⟨hiU, by simp [hia, hib]⟩
    dsimp only [mB]; rw [ifF hia]; by_cases hkb : k = b
    · rw [ifT ⟨hkb, hi'⟩, ← tML x hlt, hkb, hs.2.2 i hi']
      exact sCg (fun _ hw ↦ tME fun _ ↦ ifT ⟨hw, hi'⟩)
        fun w hw ↦ (hmk x (rx x) (fun _ _ ↦ rfl) w hw).symm
    rw [ifF (mt And.left hkb)]; dsimp only [bR]; by_cases hka : k = a
    · rw [ifF (mt And.left (hka ▸ ha0)), ← tML x hlt, hka, hs.2.1 i hi']
    have hk' : k ∈ U' := (inU' hQ hqab).mpr ⟨hkU, by simp [hka, hkb]⟩
    rw [ifT ⟨hk', hi'⟩, ifT ⟨hk', hi'⟩]
  · rintro ⟨b', r⟩ ht; refine Prod.ext (rEq (mem_product.mp ht).1 fun _ hp1 hp2 ↦ by
      simp [mB, bR, hp1, hp2, neA hp2, neB hp1]) (funext fun ⟨_, hk⟩ ↦ by simp [rx, mB, rv, hk])
private lemma s2p : ∀ k : ℕ, ∑ i ∈ range k, 2 ^ i = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by have := Nat.one_le_two_pow (n := k); rw [sum_range_succ, s2p k, pow_succ]; omega
private lemma mLt {p q : Finset (Fin N)} {b : Fin N} (hp : ∀ x ∈ p, x < b) (hbq : b ∈ q) :
    mTN p < mTN q := by
  rw [Fin.lt_def, mTN, monomialToNat_val, monomialToNat_val]
  have hs : ∑ x ∈ p, 2 ^ x.val ≤ 2 ^ b.val - 1 := calc
    ∑ x ∈ p, 2 ^ x.val = ∑ i ∈ p.image Fin.val, 2 ^ i := (sum_image fun _ _ _ _ h ↦ Fin.ext h).symm
    _ ≤ ∑ i ∈ range b.val, 2 ^ i := sum_le_sum_of_subset fun i hi ↦ by
      rcases mem_image.mp hi with ⟨x, hxp, rfl⟩; exact mem_range.mpr (hp x hxp)
    _ = 2 ^ b.val - 1 := s2p b.val
  have := single_le_sum (f := fun y : Fin N ↦ 2 ^ y.val) (fun _ _ ↦ Nat.zero_le _) hbq
  have := Nat.one_le_two_pow (n := b.val); omega
private lemma cFilt {p : Finset (Fin N)} (hp : p.card = 2) {a b : Fin N}
    (hpb : ∀ x ∈ p, x < b) (han : a ∉ p) : sCE p {a, b} = (p.filter (a < ·)).card := by
  rcases card_eq_two.mp hp with ⟨c, d, hcd, rfl⟩; wlog hcdl : c < d generalizing c d
  · simpa only [pair_comm d c] using this d c hcd.symm (pair_comm c d ▸ hp)
      (fun x hx ↦ hpb x (pair_comm c d ▸ hx)) (fun h ↦ han (pair_comm c d ▸ h))
      (lt_of_le_of_ne (not_lt.mp hcdl) hcd.symm)
  have hc := hpb c (by simp); have hd := hpb d (by simp)
  simp only [sCE, symplecticCollisionExp_def, mem_insert, mem_singleton, exists_eq_or_imp,
    exists_eq_left, forall_eq_or_imp, forall_eq]
  rcases lt_trichotomy a c with hac | rfl | hca; swap; · exact absurd (by simp) han
  · rw [filter_insert, ifT hac, filter_singleton, ifT (hac.trans hcdl), card_pair hcd, ifT]
    right; rw [Fin.lt_def] at *; omega
  · rw [ifF (by rw [Fin.lt_def] at *; omega), filter_insert, ifF (not_lt_of_gt hca),
      filter_singleton]; rcases lt_trichotomy a d with had | rfl | hda; swap; · simp at han
    · rw [ifT had, card_singleton, ifT]; rw [Fin.lt_def] at *; omega
    · rw [ifF (not_lt_of_gt hda), card_empty, ifF]; rw [Fin.lt_def] at *; omega
private abbrev cF (Q : PS N) := Q.offDiag.filter fun p ↦ mTN p.1 < mTN p.2
private abbrev cS (Q : PS N) : ℕ := ∑ p ∈ cF Q, sCE p.1 p.2
private lemma cSympB : ∀ n : ℕ, ∀ Q : PS N, Q.card = n → DP Q →
    ∃ e : ℕ, (SB Q).card = 2 ^ e ∧ cS Q ≤ ∑ q ∈ Q, monomialFreedom q ∧
      e + ∑ q ∈ Q, monomialFreedom q = cS Q + ∑ k ∈ sU Q, k.val
  | 0, Q, hc, _ => by
    obtain rfl : Q = ∅ := card_eq_zero.mp hc
    have h1 : SB (∅ : PS N) = {0} := by ext b; simp only [inSB, mem_singleton]; exact
      ⟨fun h ↦ funext fun p ↦ h.2 p (Or.inl (by simp)), fun h ↦ h ▸ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
    exact ⟨0, by simp [h1], by simp [cS, cF], by simp [cS, cF]⟩
  | n + 1, Q, hc, hQ => by
    obtain ⟨a, b, hab, hqab, hb_max⟩ := pMx hQ (card_pos.mp (by omega))
    let Q' := Q.erase {a, b}; have hQ' := dEr hQ {a, b}
    obtain ⟨e', hec, hCS', hsum'⟩ := cSympB n Q' (by
      dsimp only [Q']; have := card_erase_add_one hqab; omega) hQ'
    let kf := ((sU Q').filter (a < ·)).card
    have hUl (x) (hx : x ∈ sU Q') :=
      lt_of_le_of_ne (hb_max x ((inU' hQ hqab).mp hx).1) (neAB hQ a b hqab hx).2
    have hmlt {p} (hp : p ∈ Q') := mLt (q := {a, b}) (fun x hx ↦ hUl x (inU hp hx)) (by simp)
    have hkf : kf = ∑ p ∈ Q', sCE p {a, b} := by
      have hf : (sU Q').filter (a < ·) = Q'.biUnion (·.filter (a < ·)) := by
        ext x; simp only [sU, mem_filter, mem_biUnion, id_eq]; tauto
      dsimp only [kf]; rw [hf, card_biUnion fun p₁ h₁ p₂ h₂ he ↦ disjoint_filter_filter
        (hQ'.2 p₁ h₁ p₂ h₂ he)]; exact sum_congr rfl fun p hp ↦ (cFilt (hQ'.1 p hp)
        (fun x hx ↦ hUl x (inU hp hx)) fun ha ↦ (neAB hQ a b hqab (inU hp ha)).1 rfl).symm
    have hoff : cF Q = cF Q' ∪ Q'.image (·, {a, b}) := by
      ext ⟨p₁, p₂⟩; simp only [cF, mem_filter, mem_offDiag, mem_union, mem_image]; constructor
      · rintro ⟨⟨h1, h2, hn⟩, hl⟩; rcases eq_or_ne p₂ {a, b} with rfl | h2n
        · exact Or.inr ⟨p₁, mem_erase.mpr ⟨hn, h1⟩, rfl⟩
        exact Or.inl ⟨⟨mem_erase.mpr ⟨fun e ↦ lt_irrefl _
          (e ▸ hl.trans (hmlt (mem_erase.mpr ⟨h2n, h2⟩))), h1⟩, mem_erase.mpr ⟨h2n, h2⟩, hn⟩, hl⟩
      · rintro (⟨⟨h1, h2, hn⟩, hl⟩ | ⟨p, hp, e⟩)
        · exact ⟨⟨mem_of_mem_erase h1, mem_of_mem_erase h2, hn⟩, hl⟩
        · cases e; exact ⟨⟨mem_of_mem_erase hp, hqab, (mem_erase.mp hp).1⟩, hmlt hp⟩
    have hCs : cS Q = cS Q' + kf := by
      have hd : Disjoint (cF Q') (Q'.image (·, {a, b})) := disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases mem_image.mp h2 with ⟨_, _, rfl⟩
        exact (mem_erase.mp (mem_offDiag.mp (mem_filter.mp h1).1).2.1).1 rfl
      dsimp only [cS]; rw [hoff, sum_union hd, sum_image fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1,
        ← hkf]
    have hfr : monomialFreedom {a, b} = a.val + b.val - 1 ∧ 1 ≤ b.val := by
      have h2 := two_mul_monomialFreedom_add ({a, b} : Finset (Fin N))
      rw [card_pair hab.ne, sum_pair hab.ne] at h2; exact ⟨by omega, Nat.zero_lt_of_lt hab⟩
    have hSs : ∑ q ∈ Q, monomialFreedom q =
        (∑ q ∈ Q', monomialFreedom q) + (a.val + b.val - 1) := by
      rw [← add_sum_erase Q monomialFreedom hqab, add_comm, hfr.1]
    have hkl : kf ≤ a.val + b.val - 1 := by
      have hle := card_le_card (s := (sU Q').filter (a < ·)) (t := (Iio b).erase a) fun x hx ↦
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne', mem_Iio.mpr (hUl x (mem_filter.mp hx).1)⟩
      rw [card_erase_of_mem (mem_Iio.mpr hab), Fin.card_Iio] at hle
      have := hfr.2; change kf ≤ _; dsimp only [kf]; omega
    have hUs : ∑ k ∈ sU Q, k.val = (∑ k ∈ sU Q', k.val) + ((a.val + b.val - 1) + 1) := by
      have hs := sum_sdiff (fun _ ↦ inU hqab : ∀ k ∈ ({a, b} : Finset (Fin N)), k ∈ sU Q)
        (f := fun k : Fin N ↦ k.val)
      rw [← uEr hQ hqab, sum_pair hab.ne] at hs
      change (∑ k ∈ sU Q', k.val) + (a.val + b.val) = _ at hs; have := hfr.2; omega
    refine ⟨e' + 1 + kf, ?_, by rw [hCs, hSs]; exact add_le_add hCS' hkl,
      by rw [hCs, hSs, hUs]; omega⟩
    rw [cStep hQ hab hqab hb_max, hec]; change 2 ^ e' * 2 ^ kf * 2 = 2 ^ (e' + 1 + kf)
    rw [← pow_add, ← pow_succ]; congr 1; omega

private noncomputable def fB (Q : PS N) (j : Fin N) : Finset (Ix N) := by
  classical
  exact ((oU (sU Q) j).sigma fun _ ↦ univ) ∪ (univ.filter fun p : Ix N ↦ p.1 = j ∧ p.2.1 ∈ sU Q)
private lemma inFB {Q : PS N} {j : Fin N} {p : Ix N} :
    p ∈ fB Q j ↔ p.1 ∉ insert j (sU Q) ∨ (p.1 = j ∧ p.2.1 ∈ sU Q) := by simp [fB]
private lemma cFreeB {Q : PS N} {j : Fin N} :
    (fB Q j).card = (sU Q ∩ Iio j).card + ∑ k ∈ oU (sU Q) j, k.val := by
  classical
  let U := sU Q; let F := univ.filter fun p : Ix N ↦ p.1 = j ∧ p.2.1 ∈ U
  have hd : Disjoint ((oU U j).sigma fun _ ↦ (univ : Finset (Iio _))) F := disjoint_left.mpr
    fun _ h1 h2 ↦ (mem_sdiff.mp (mem_sigma.mp h1).1).2
      ((mem_filter.mp h2).2.1 ▸ mem_insert_self _ _)
  have hB : F.card = (U ∩ Iio j).card := card_bij' (fun p _ ↦ p.2.1) (fun i hi ↦ ⟨j, ⟨i,
    (mem_inter.mp hi).2⟩⟩) (fun p hp ↦ let h := (mem_filter.mp hp).2; mem_inter.mpr
    ⟨h.2, h.1 ▸ p.2.2⟩) (fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, ⟨rfl, (mem_inter.mp hi).1⟩⟩)
    (fun ⟨_, _⟩ hp ↦ by have h := (mem_filter.mp hp).2.1; subst h; rfl) fun _ _ ↦ rfl
  rw [fB, card_union_of_disjoint hd, hB, card_sigma, add_comm]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [card_univ, Fintype.card_coe, Fin.card_Iio])
private def bfV (F : Finset (Ix N)) (bf : F → ZMod 2) (p : Ix N) : ZMod 2 :=
  if h : p ∈ F then bf ⟨p, h⟩ else 0
private def mBS (U : Finset (Fin N)) (b_U b_f : BP N) : BP N :=
  fun p ↦ if p.1 ∈ U ∧ p.2.1 ∈ U then b_U p else b_f p
private lemma hoS {Q : PS N} {j : Fin N} (hjU : j ∉ sU Q) (bU : BP N) (bf : fB Q j → ZMod 2) :
    ∀ u ∉ sU Q, ∀ k ∈ sU Q, tM (mBS (sU Q) bU (bfV (fB Q j) bf)) u k = 0 := fun u hu k hk ↦ by
  dsimp only [tM]; split_ifs with h1 h2; · exact absurd h1 fun h ↦ hu (h ▸ hk)
  · simp [mBS, bfV, hu, show (⟨k, ⟨u, h2⟩⟩ : Ix N) ∉ fB Q j from
      fun h ↦ (inFB.mp h).elim (· (mem_insert_of_mem hk)) fun e ↦ hjU (e.1 ▸ hk)]
  · rfl
private noncomputable def eU {Q : PS N} (hQ : DP Q) (j : Fin N) (m : BP N)
    (hm : ∀ u ∉ sU Q, ∀ k ∈ sU Q, tM m u k = 0) : BV N := fun i ↦ if hi : i ∈ sU Q then
  (Equiv.ofBijective (epsMap Q (tM m)) (epsBij hQ (tMT m) hm)).symm
    (fun u ↦ qE Q (tM m u.1) + if u.1 < j then tM m u.1 j else 0) ⟨i, hi⟩ else 0
private lemma eUSp {Q : PS N} (hQ : DP Q) (j : Fin N) (m : BP N)
    (hm : ∀ u ∉ sU Q, ∀ k ∈ sU Q, tM m u k = 0) {u : Fin N} (hu : u ∈ sU Q) :
    sy Q (tM m u) (eU hQ j m hm) = qE Q (tM m u) + if u < j then tM m u j else 0 := by
  let lE := Equiv.ofBijective (epsMap Q (tM m)) (epsBij hQ (tMT m) hm)
  let tg : sU Q → ZMod 2 := fun v ↦ qE Q (tM m v.1) + if v.1 < j then tM m v.1 j else 0
  exact (sCg (fun _ _ ↦ rfl) fun _ _ ↦ rfl : sy Q (tM m u) (eU hQ j m hm) = epsMap Q (tM m)
    (lE.symm tg) ⟨u, hu⟩).trans (congr_fun (lE.apply_symm_apply tg) ⟨u, hu⟩)
private lemma cStab {Q : PS N} {j : Fin N} (hQ : DP Q) (hj : ∀ q ∈ Q, j ∉ q) :
    (sF (qP Q j)).card = (SB Q).card * 2 ^ (fB Q j).card * 2 ^ (oU (sU Q) j).card := by
  classical
  let U := sU Q; have hjU : j ∉ U := by simpa [U, sU] using hj
  let T := (SB Q) ×ˢ ((univ : Finset (fB Q j → ZMod 2)) ×ˢ (univ : Finset (oU U j → ZMod 2)))
  have hT : T.card = (SB Q).card * 2 ^ (fB Q j).card * 2 ^ (oU U j).card := by
    simp only [T, card_product, card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card]; ring
  rw [← hT]; refine card_bij' (fun p _ ↦ (bR U p.1, fun q ↦ p.1 q.1, fun k ↦ p.2 k.1))
    (fun ⟨bU, bf, ef⟩ _ ↦ let m := mBS U bU (bfV (fB Q j) bf); let eu := eU hQ j m (hoS hjU _ _)
      (m, fun k ↦ if hk : k ∈ U then eu k else if kj : k = j then qE Q eu
        else ef ⟨k, mem_sdiff.mpr ⟨mem_univ _, by simp [hk, kj]⟩⟩)) ?_ ?_ ?_ ?_
  · rintro ⟨b, eps⟩ hp; have h := (rIff hQ hj ((lEP N).symm (b, eps))).mp (inSF.mp hp)
    rw [lP] at h; exact mem_product.mpr ⟨rMem fun u _ v _ ↦ h.2.1 u v,
      mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
  · rintro ⟨bU, bf, ef⟩ ht; rcases inSB.mp (mem_product.mp ht).1 with ⟨hPb, _⟩
    let m := mBS U bU (bfV (fB Q j) bf); refine inSF.mpr ?_; rw [rIff hQ hj, lP, tP]
    refine ⟨rfl, (pOU (hoS hjU _ _)).mpr fun u hu v hv ↦ ?_,
        fun u hu huU ↦ ?_, fun u huU ↦ ?_, ?_⟩
    · exact (sCg (fun _ hk ↦ (tME fun _ ↦ ifT ⟨hk, hu⟩).symm)
        fun _ hk ↦ (tME fun _ ↦ ifT ⟨hk, hv⟩).symm).symm.trans (hPb u v)
    · simp [tM, mBS, bfV, (mem_Iio.mp hu).ne, hu, hjU, show (⟨j, ⟨u, hu⟩⟩ : Ix N) ∉ fB Q j from
        fun h ↦ (inFB.mp h).elim (· (mem_insert_self _ _)) fun he ↦ huU he.2]
    · exact (sCg (fun _ _ ↦ rfl) fun _ hk ↦ by rw [dite_eq_left hk]).trans
        (eUSp hQ j m (hoS hjU _ _) huU)
    · rw [dite_eq_right hjU, dite_eq_left rfl]; exact qEC fun _ hkU ↦ by rw [dite_eq_left hkU]
  · rintro ⟨b, eps⟩ hp; obtain ⟨_, hP, hjo, hU, hej⟩ :=
      (rIff hQ hj ((lEP N).symm (b, eps))).mp (inSF.mp hp)
    rw [lP] at hP hjo hU; rw [tP] at hU hej; have ho := (eqPS Q.card rfl hQ hQ (tMT b) hP).2
    let bf0 : fB Q j → ZMod 2 := fun q ↦ b q.1; let m := mBS U (bR U b) (bfV (fB Q j) bf0)
    let ho3 := hoS hjU (bR U b) bf0; have hmk : m = b := by
      ext ⟨k, ⟨i, hik⟩⟩; have hlt := mem_Iio.mp hik
      by_cases h1 : k ∈ U ∧ i ∈ U; · simp [m, mBS, bR, h1]
      by_cases h2 : (⟨k, ⟨i, hik⟩⟩ : Ix N) ∈ fB Q j; · simp [m, mBS, bfV, bf0, h1, h2]
      have hn2 := mt inFB.mpr h2; push Not at hn2; by_cases hkj : k = j
      · subst hkj; simp [m, mBS, bfV, h1, h2, ← tML b hlt, hjo i hik (hn2.2 rfl)]
      have hkU := (mem_insert.mp hn2.1).resolve_left hkj
      simp [m, mBS, bfV, h1, h2, ← tML b hlt, ho i (fun hi ↦ h1 ⟨hkU, hi⟩) k hkU]
    let eu := eU hQ j m ho3; have heU : ∀ i ∈ U, eu i = eps i := by
      have hfn : (fun v : sU Q ↦ eu v.1) = fun v ↦ eps v.1 := (epsBij hQ (tMT m) ho3).1
        (funext fun ⟨u, hu⟩ ↦ by rw [epsE, epsE, eUSp hQ j m ho3 hu, hmk]; exact (hU u hu).symm)
      exact fun i hi ↦ congr_fun hfn ⟨i, hi⟩
    refine Prod.ext hmk (funext fun k ↦ ?_); dsimp only
    by_cases hkU : k ∈ U; · rw [dite_eq_left hkU]; exact heU k hkU
    rw [dite_eq_right hkU]; split_ifs with hkj
    · subst hkj; rw [hej]; exact qEC fun i hi ↦ heU i hi
    · rfl
  · rintro ⟨bU, bf, ef⟩ ht; refine Prod.ext (rEq (mem_product.mp ht).1 fun _ h1 h2 ↦ ifT ⟨h1, h2⟩)
      (Prod.ext (funext fun ⟨p, hp⟩ ↦ by simp [mBS, bfV, hp, show ¬(p.1 ∈ U ∧ p.2.1 ∈ U) from
        fun h ↦ (inFB.mp hp).elim (· (mem_insert_of_mem h.1)) fun he ↦ hjU (he.1 ▸ h.1)])
        (funext fun ⟨k, hk⟩ ↦ by have h : k ≠ j ∧ k ∉ U := by simpa [oU] using hk
                                 dsimp only; rw [dite_eq_right h.2, dite_eq_right h.1]))
/-- **Theorem 2 (Exact Orbit Size for Quadratic+Linear Seeds)**: if `Q` is a nonempty set of
pairwise disjoint quadratic monomials and `j` is outside the quadratic support, then
`(ltaOrbit (quadLinearSeedPoly Q j)).card = 2 ^ quadLinearExp Q j`. -/
theorem card_ltaOrbit_quadLinearSeedPoly {N : ℕ} {Q : Finset (Finset (Fin N))} {j : Fin N}
    (_hQ_ne : Q.Nonempty) (hQ_card : ∀ q ∈ Q, q.card = 2)
    (hQ_disj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Disjoint q₁ q₂) (hj : ∀ q ∈ Q, j ∉ q) :
    (ltaOrbit (quadLinearSeedPoly Q j)).card = 2 ^ quadLinearExp Q j := by
  classical
  let hQ : DP Q := ⟨hQ_card, hQ_disj⟩
  have hjU : j ∉ sU Q := by simpa [sU] using hj
  obtain ⟨e, he, hCS, hse⟩ := cSympB Q.card Q rfl hQ
  have hst : (sF (qP Q j)).card = 2 ^ (e + ((sU Q ∩ Iio j).card + ∑ k ∈ oU (sU Q) j, k.val) +
      (oU (sU Q) j).card) := by rw [cStab hQ hj, he, cFreeB, ← pow_add, ← pow_add, add_assoc]
  have h1 : monomialFreedomAt (sU Q) j + (sU Q ∩ Iio j).card = j.val := by
    rw [monomialFreedomAt_def, inter_comm]; have h := card_sdiff_add_card_inter (Iio j) (sU Q)
    rwa [Fin.card_Iio] at h
  have h2 : (sU Q).card = 2 * Q.card := by
    have hs : ∑ q ∈ Q, (id q).card = ∑ _q ∈ Q, 2 := sum_congr rfl fun q hq ↦ hQ.1 q hq
    rw [card_biUnion (t := id) hQ.2, hs, sum_const, smul_eq_mul, mul_comm]
  have h3 : (2 * Q.card + 1) + (oU (sU Q) j).card = N := by
    have h := card_sdiff_add_card_inter (univ : Finset (Fin N)) (insert j (sU Q))
    rwa [univ_inter, card_univ, Fintype.card_fin, card_insert_of_notMem hjU, h2, add_comm] at h
  have h4 : (∑ k ∈ sU Q, k.val) + j.val + ∑ k ∈ oU (sU Q) j, k.val = ∑ k : Fin N, k.val := by
    have hs := sum_sdiff (subset_univ (insert j (sU Q))) (f := fun k : Fin N ↦ k.val)
    rw [sum_insert hjU] at hs
    change (∑ k ∈ oU (sU Q) j, k.val) + (j.val + ∑ k ∈ sU Q, k.val) = _ at hs; omega
  have h5 : (e + ((sU Q ∩ Iio j).card + ∑ k ∈ oU (sU Q) j, k.val) + (oU (sU Q) j).card) +
      quadLinearExp Q j = N + ∑ k : Fin N, k.val := by
    rw [quadLinearExp_def]; change (e + ((sU Q ∩ Iio j).card + ∑ k ∈ oU (sU Q) j, k.val) +
      (oU (sU Q) j).card) + (2 * Q.card + (∑ q ∈ Q, monomialFreedom q) - cS Q + 1 +
      monomialFreedomAt (sU Q) j) = _; omega
  have ho := oStab (qP Q j); rw [hst] at ho
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : (0 : ℕ) < 2) _)
    (by rw [ho, ← pow_add, add_comm (quadLinearExp Q j), h5])
end OrbitSize
end Papers.arxiv_2601_10362
