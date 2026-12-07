module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.ExecUnfolding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Polynomial-Time Certificates for Mixed-Radix Encoding and Bounded Unfolding

Establishes unconditional `ComputableInPolyTime` certificates for the mixed-radix vector encoding
primitives (`radixProd`, `decodeVec`, `encodeVecCapped`), the fresh bottom proposition `botAP`,
and the plain-table bounded unfolding builder `buildUnfoldingTable` (`Complexity.ExecUnfolding`).

## Main results

* `Papers.arxiv_2207_09707.computableInPolyTime_radixProd`,
  `computableInPolyTime_decodeVec`, `computableInPolyTime_encodeVecCapped`: polynomial-time
  mixed-radix primitives (reused by the coalition product graph in `Complexity.Membership`).
* `Papers.arxiv_2207_09707.computableInPolyTime_botAP`: polynomial-time fresh AP computation.
* `Papers.arxiv_2207_09707.computableInPolyTime_buildUnfoldingTable`: polynomial-time bounded
  unfolding arena construction with unary padding `pad`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing.MultiTapeTM

private theorem poly_congr {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem computableInPolyTime_binaryMax :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h := (ComputableInPolyTime.binary_le).ite'
    (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat)
  exact poly_congr h fun ⟨a, b⟩ => by
    by_cases hab : a ≤ b
    · simp [hab]
    · simp [hab, max_eq_left (by omega : b ≤ a)]

private theorem computableInPolyTime_maxNatList :
    ComputableInPolyTime maxNatList (encList encNat) encNat := by
  refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encNat) (encB := encNat)
    (encL := encList encNat)
    (par := fun _ => false) (list := id) (init := fun _ => 0)
    (step := fun _ a b => max a b)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    (computableInPolyTime_binaryMax.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
    (B := fun l => (encList encNat l).length)
    (PolyBounded.of_forall_le 1 1 fun l => by simp only [one_mul, pow_one]; omega)
    (fun l i _ => ?_)
  have haux : ∀ (xs : List ℕ) (init : ℕ),
      (encNat init).length ≤ (encList encNat l).length →
      (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
      (encNat (xs.foldl max init)).length ≤ (encList encNat l).length := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hxs
      simp only [List.foldl_cons]
      apply ih
      · rcases max_cases init x with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hi
        · rw [hm]; exact hxs x (List.mem_cons_self ..)
      · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  exact haux (l.take i) 0 (by simp [encNat_apply]) fun x hx =>
    (inferInstance : SizedListEncoding encNat (encList encNat)).length_elem_le l x
      (List.mem_of_mem_take hx)

private theorem computableInPolyTime_maxTokenAP :
    ComputableInPolyTime maxTokenAP (encList (encPair encNat encNat)) encNat := by
  let encTok := encPair encNat encNat
  refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encTok) (encB := encNat)
    (encL := encList encTok)
    (par := fun _ => false) (list := id) (init := fun _ => 0)
    (step := fun _ a t => max a t.2)
    (ComputableInPolyTime.const false) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    (computableInPolyTime_binaryMax.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
    (B := fun l => (encList encTok l).length)
    (PolyBounded.of_forall_le 1 1 fun _ => by
      dsimp only [encTok]; simp only [one_mul, pow_one]; omega)
    (fun l i _ => ?_)
  have haux : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
      (encNat init).length ≤ (encList encTok l).length →
      (∀ t ∈ xs, (encNat t.2).length ≤ (encList encTok l).length) →
      (encNat (xs.foldl (fun a t => max a t.2) init)).length ≤ (encList encTok l).length := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons t xs ih =>
      intro init hi hxs
      simp only [List.foldl_cons]
      apply ih
      · rcases max_cases init t.2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hi
        · rw [hm]; exact hxs t (List.mem_cons_self ..)
      · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  refine haux (l.take i) 0 (by simp [encNat_apply]) fun t ht => ?_
  have h1 := (inferInstance : SizedListEncoding encTok (encList encTok)).length_elem_le l t
    (List.mem_of_mem_take ht)
  have h2 : (encNat t.2).length ≤ (encTok t).length := by
    dsimp only [encTok]; rw [length_encPair]; omega
  omega

/-- `botAP` is computable in polynomial time. -/
theorem computableInPolyTime_botAP :
    ComputableInPolyTime botAP encBoundedCarefulInstance encNat := by
  have hmLbl : ComputableInPolyTime
      (fun l : List (List ℕ) => l.foldl (fun acc row => max acc (maxNatList row)) 0)
      (encList (encList encNat)) encNat := by
    refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encList encNat)
      (encB := encNat) (encL := encList (encList encNat))
      (par := fun _ => false) (list := id) (init := fun _ => 0)
      (step := fun _ acc row => max acc (maxNatList row))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      (computableInPolyTime_binaryMax.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (computableInPolyTime_maxNatList.comp (ComputableInPolyTime.snd _ _))))
      (B := fun l => (encList (encList encNat) l).length)
      (PolyBounded.of_forall_le 1 1 fun l => by simp only [one_mul, pow_one]; omega)
      (fun l i _ => ?_)
    have hrow : ∀ row ∈ l,
        (encNat (maxNatList row)).length ≤ (encList (encList encNat) l).length := by
      intro row hrow
      have h1 := (inferInstance : SizedListEncoding (encList encNat)
        (encList (encList encNat))).length_elem_le l row hrow
      have haux : ∀ (xs : List ℕ) (init : ℕ),
          (encNat init).length ≤ (encList encNat row).length →
          (∀ x ∈ xs, (encNat x).length ≤ (encList encNat row).length) →
          (encNat (xs.foldl max init)).length ≤ (encList encNat row).length := by
        intro xs; induction xs with
        | nil => intro init hi _; exact hi
        | cons x xs ih =>
          intro init hi hxs; simp only [List.foldl_cons]
          apply ih
          · rcases max_cases init x with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hi
            · rw [hm]; exact hxs x (List.mem_cons_self ..)
          · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have h2 := haux row 0 (by simp [encNat_apply]) fun x hx =>
        (inferInstance : SizedListEncoding encNat (encList encNat)).length_elem_le row x hx
      rw [maxNatList_eq]
      omega
    have haux2 : ∀ (rs : List (List ℕ)) (init : ℕ),
        (encNat init).length ≤ (encList (encList encNat) l).length →
        (∀ r ∈ rs, (encNat (maxNatList r)).length ≤ (encList (encList encNat) l).length) →
        (encNat (rs.foldl (fun a r => max a (maxNatList r)) init)).length ≤
          (encList (encList encNat) l).length := by
      intro rs; induction rs with
      | nil => intro init hi _; exact hi
      | cons r rs ih =>
        intro init hi hrs; simp only [List.foldl_cons]
        apply ih
        · rcases max_cases init (maxNatList r) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hi
          · rw [hm]; exact hrs r (List.mem_cons_self ..)
        · exact fun y hy => hrs y (List.mem_cons_of_mem _ hy)
    exact haux2 (l.take i) 0 (by simp [encNat_apply]) fun r hr => hrow r (List.mem_of_mem_take hr)
  have hmPl : ComputableInPolyTime
      (fun l : List (LTLFormula ℕ) => l.foldl (fun acc φ => max acc (maxTokenAP φ.toTokens)) 0)
      (encList encLTLFormula) encNat := by
    refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encLTLFormula)
      (encB := encNat) (encL := encList encLTLFormula)
      (par := fun _ => false) (list := id) (init := fun _ => 0)
      (step := fun _ acc φ => max acc (maxTokenAP φ.toTokens))
      (ComputableInPolyTime.const false) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      (computableInPolyTime_binaryMax.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((computableInPolyTime_maxTokenAP.comp computableInPolyTime_toTokens).comp
            (ComputableInPolyTime.snd _ _))))
      (B := fun l => (encList encLTLFormula l).length)
      (PolyBounded.of_forall_le 1 1 fun l => by simp only [one_mul, pow_one]; omega)
      (fun l i _ => ?_)
    have hphi : ∀ φ ∈ l,
        (encNat (maxTokenAP φ.toTokens)).length ≤ (encList encLTLFormula l).length := by
      intro φ hφ
      have h1 := (inferInstance : SizedListEncoding encLTLFormula
        (encList encLTLFormula)).length_elem_le l φ hφ
      have haux : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
          (encNat init).length ≤ (encLTLFormula φ).length →
          (∀ t ∈ xs, (encNat t.2).length ≤ (encLTLFormula φ).length) →
          (encNat (xs.foldl (fun a t => max a t.2) init)).length ≤ (encLTLFormula φ).length := by
        intro xs; induction xs with
        | nil => intro init hi _; exact hi
        | cons t xs ih =>
          intro init hi hxs; simp only [List.foldl_cons]
          apply ih
          · rcases max_cases init t.2 with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hi
            · rw [hm]; exact hxs t (List.mem_cons_self ..)
          · exact fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      have h2 := haux φ.toTokens 0 (by simp [encNat_apply]) fun t ht => by
        have ht1 := (inferInstance : SizedListEncoding (encPair encNat encNat)
          (encList (encPair encNat encNat))).length_elem_le φ.toTokens t ht
        have ht2 : (encNat t.2).length ≤ (encPair encNat encNat t).length := by
          rw [length_encPair]; omega
        have heq : (encLTLFormula φ).length =
            (encList (encPair encNat encNat) φ.toTokens).length :=
          congrArg List.length (encLTLFormula_apply φ)
        omega
      rw [maxTokenAP_eq]
      omega
    have haux2 : ∀ (rs : List (LTLFormula ℕ)) (init : ℕ),
        (encNat init).length ≤ (encList encLTLFormula l).length →
        (∀ φ ∈ rs, (encNat (maxTokenAP φ.toTokens)).length ≤ (encList encLTLFormula l).length) →
        (encNat (rs.foldl (fun a φ => max a (maxTokenAP φ.toTokens)) init)).length ≤
          (encList encLTLFormula l).length := by
      intro rs; induction rs with
      | nil => intro init hi _; exact hi
      | cons φ rs ih =>
        intro init hi hrs; simp only [List.foldl_cons]
        apply ih
        · rcases max_cases init (maxTokenAP φ.toTokens) with ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; exact hi
          · rw [hm]; exact hrs φ (List.mem_cons_self ..)
        · exact fun y hy => hrs y (List.mem_cons_of_mem _ hy)
    exact haux2 (l.take i) 0 (by simp [encNat_apply]) fun φ hφ => hphi φ (List.mem_of_mem_take hφ)
  have hmaxAP : ComputableInPolyTime maxAP encBoundedCarefulInstance encNat :=
    computableInPolyTime_binaryMax.comp
      ((hmLbl.comp computableInPolyTime_labels).prod
        (computableInPolyTime_binaryMax.comp
          ((hmPl.comp computableInPolyTime_playerObjs).prod
            (computableInPolyTime_maxTokenAP.comp
              (computableInPolyTime_toTokens.comp computableInPolyTime_globalObj)))))
  exact ComputableInPolyTime.binary_add' hmaxAP (ComputableInPolyTime.const 1)

/-- `radixProd` is computable in polynomial time (with unary radices and `pad`). -/
theorem computableInPolyTime_radixProd :
    ComputableInPolyTime (fun p : List ℕ × ℕ => radixProd p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  let encIn := encPair (encList encUnary) encUnary
  refine ComputableInPolyTime.foldlWith (encP := encUnary) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary)
    (par := Prod.snd) (list := Prod.fst) (init := fun _ => 1)
    (step := fun pad acc m => min (acc * m) (pad + 1))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_mul.comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))).prod
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.const 1))))
    (B := fun p => (encIn p).length + 1)
    (PolyBounded.of_forall_le 1 1 fun _ => by
      dsimp only [encIn]; simp only [one_mul, pow_one]; exact le_rfl)
    (fun p i _ => ?_)
  have hle := radixProd_fold_le (p.1.take i) p.2 1 (by omega)
  have hp2 : p.2 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  simp only [encUnary_apply, List.length_replicate]
  omega

/-- `decodeVec` is computable in polynomial time (with unary radices and code). -/
theorem computableInPolyTime_decodeVec :
    ComputableInPolyTime (fun p : List ℕ × ℕ => decodeVec p.1 p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  let encIn := encPair (encList encUnary) encUnary
  let encSt := encPair encUnary (encList encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (Bool × (ℕ × List ℕ)) × ℕ => (q.1.2.1 / q.2, q.1.2.2 ++ [q.1.2.1 % q.2]))
      (encPair (encPair encBool encSt) encUnary) encSt := by
    let encS := encPair (encPair encBool encSt) encUnary
    have hc : ComputableInPolyTime (fun q : (Bool × (ℕ × List ℕ)) × ℕ => q.1.2.1) encS encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hacc : ComputableInPolyTime (fun q : (Bool × (ℕ × List ℕ)) × ℕ => q.1.2.2)
        encS (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hm : ComputableInPolyTime (fun q : (Bool × (ℕ × List ℕ)) × ℕ => q.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_div' hc hm).prod
      ((ComputableInPolyTime.listAppend encUnary).comp
        (hacc.prod ((ComputableInPolyTime.cons encUnary).comp
          ((ComputableInPolyTime.unary_mod' hc hm).prod (ComputableInPolyTime.const [])))))
  have hfold : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        p.1.foldl (fun (st : ℕ × List ℕ) m => (st.1 / m, st.2 ++ [st.1 % m])) (p.2, []))
      encIn encSt := by
    refine ComputableInPolyTime.foldlWith (encP := encBool) (encA := encUnary) (encB := encSt)
      (encL := encList encUnary)
      (par := fun _ => false) (list := Prod.fst) (init := fun p => (p.2, []))
      (step := fun _ st m => (st.1 / m, st.2 ++ [st.1 % m]))
      (ComputableInPolyTime.const false) (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const [])) hstep
      (B := fun p => 5 * ((encIn p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 5 2 fun _ => by dsimp only [encIn]; exact le_rfl)
      (fun p i _ => ?_)
    have hinv : ∀ (l : List ℕ) (c : ℕ) (acc : List ℕ),
        c ≤ p.2 → (∀ y ∈ acc, y ≤ p.2) →
        let res := l.foldl (fun (st : ℕ × List ℕ) m => (st.1 / m, st.2 ++ [st.1 % m])) (c, acc)
        res.1 ≤ p.2 ∧ res.2.length = acc.length + l.length ∧ ∀ y ∈ res.2, y ≤ p.2 := by
      intro l
      induction l with
      | nil => intro c acc hc hacc; exact ⟨hc, by simp, hacc⟩
      | cons m l ih =>
        intro c acc hc hacc
        simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := ih (c / m) (acc ++ [c % m]) (le_trans (Nat.div_le_self c m) hc)
          fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact hacc y hy
            · rw [List.mem_singleton.mp hy]; exact le_trans (Nat.mod_le c m) hc
        exact ⟨h1, by simp at h2 ⊢; omega, h3⟩
    set res := (p.1.take i).foldl
      (fun (st : ℕ × List ℕ) m => (st.1 / m, st.2 ++ [st.1 % m])) (p.2, [])
    obtain ⟨hc_le, hlen_eq, helem_le⟩ := hinv (p.1.take i) p.2 [] le_rfl (fun _ h => by simp at h)
    have hres1_le : res.1 ≤ p.2 := hc_le
    have hp1_le : p.1.length ≤ (encIn p).length := by
      have h1 := (inferInstance : SizedListEncoding encUnary (encList encUnary)).length_le p.1
      have h2 : (encList encUnary p.1).length ≤ (encIn p).length := by
        dsimp only [encIn]; rw [length_encPair]; omega
      omega
    have hp2_le : p.2 ≤ (encIn p).length := by
      dsimp only [encIn]; rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate]; omega
    have hlist := length_encList_le encUnary res.2 (b := (encIn p).length) fun y hy => by
      have := helem_le y hy
      simp only [encUnary_apply, List.length_replicate]
      omega
    have hres_len : res.2.length ≤ (encIn p).length := by
      rw [hlen_eq]; simp; omega
    have hmul : res.2.length * (2 * (encIn p).length + 1) ≤
        3 * ((encIn p).length + 1) ^ 2 := by
      have h1 : 2 * (encIn p).length + 1 ≤ 3 * ((encIn p).length + 1) := by omega
      calc _ ≤ ((encIn p).length + 1) * (3 * ((encIn p).length + 1)) :=
              Nat.mul_le_mul (by omega) h1
        _ = 3 * ((encIn p).length + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]
    have hsq : (encIn p).length + 1 ≤ ((encIn p).length + 1) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    dsimp only [encSt]
    rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    omega
  exact (ComputableInPolyTime.snd _ _).comp hfold

/-- `encodeVecCapped` is computable in polynomial time (with unary radices, values, and `pad`). -/
theorem computableInPolyTime_encodeVecCapped :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => encodeVecCapped p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) encUnary := by
  let encIn := encPair (encPair (encList encUnary) (encList encUnary)) encUnary
  have hrad : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        min (q.1.2 * q.1.1.1.1.getD q.2 1 + q.1.1.1.2.getD q.2 0) (q.1.1.2 + 1))
      (encPair (encPair encIn encUnary) encUnary) encUnary := by
    have hp := (ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hacc := (ComputableInPolyTime.snd encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hr := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    have hradS := hrad.comp hp
    have hvalS := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hp
    have hpadS := (ComputableInPolyTime.snd _ _).comp hp
    exact poly_congr
      (ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul.comp
              (hacc.prod (ComputableInPolyTime.listGetDWithInput hradS hr 1)))
            (ComputableInPolyTime.listGetDWithInput hvalS hr 0)).prod
          (ComputableInPolyTime.unary_add' hpadS (ComputableInPolyTime.const 1))))
      fun _ => rfl
  refine ComputableInPolyTime.foldlWith (encP := encIn) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary)
    (par := id) (list := fun p => (List.range p.1.1.length).reverse) (init := fun _ => 0)
    (step := fun p acc r => min (acc * p.1.1.getD r 1 + p.1.2.getD r 0) (p.2 + 1))
    ComputableInPolyTime.id'
    ((ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hrad)))
    (ComputableInPolyTime.const 0) hstep
    (B := fun p => (encIn p).length + 1)
    (PolyBounded.of_forall_le 1 1 fun _ => by
      dsimp only [encIn]; simp only [one_mul, pow_one]; exact le_rfl)
    (fun p i _ => ?_)
  have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ p.2 + 1 →
      l.foldl (fun a r => min (a * p.1.1.getD r 1 + p.1.2.getD r 0) (p.2 + 1)) acc ≤ p.2 + 1 := by
    intro l; induction l with
    | nil => intro acc h; exact h
    | cons r l ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (min_le_right _ _)
  have hp2 : p.2 ≤ (encIn p).length := by
    dsimp only [encIn]; rw [length_encPair]
    simp only [encUnary_apply, List.length_replicate]; omega
  dsimp only [id, encUnary_apply]
  rw [List.length_replicate]
  exact le_trans (hle _ 0 (by omega)) (by omega)

private theorem computableInPolyTime_bitsGetDFalseU :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool :=
  poly_congr
    (ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.bitsGetElem? (ComputableInPolyTime.fst encBits encUnary)
        (ComputableInPolyTime.snd encBits encUnary))
      (ComputableInPolyTime.const false))
    fun ⟨_, _⟩ => List.getD_eq_getElem?_getD.symm

private theorem computableInPolyTime_unfoldEdgeBool :
    ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        unfoldEdgeBool p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encBoundedCarefulInstance (encList encUnary))
        (encPair encUnary encUnary)) (encPair encUnary encUnary)) encBool := by
  let encA := encPair encBoundedCarefulInstance (encList encUnary)
  let encB := encPair encUnary encUnary
  let encIn := encPair (encPair encA encB) encB
  have hinst : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
      encIn encBoundedCarefulInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hrad : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcCard : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hpad : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2)
      encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hu : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hv : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hu1 := ComputableInPolyTime.unary_sub.comp (hu.prod (ComputableInPolyTime.const 1))
  have hv1 := ComputableInPolyTime.unary_sub.comp (hv.prod (ComputableInPolyTime.const 1))
  have hsIdx := ComputableInPolyTime.unary_div' hu1 hcCard
  have hcIdx := ComputableInPolyTime.unary_mod' hu1 hcCard
  have hcVec := computableInPolyTime_decodeVec.comp (hrad.prod hcIdx)
  have hs' := ComputableInPolyTime.unary_div' hv1 hcCard
  have hc' := ComputableInPolyTime.unary_mod' hv1 hcCard
  have hedges := computableInPolyTime_edges.comp hinst
  have hcosts := computableInPolyTime_costs.comp hinst
  have hbounds := computableInPolyTime_bounds.comp hinst
  have hedgeRow := ComputableInPolyTime.listGetDWithInput hedges hsIdx []
  have hcostRow := ComputableInPolyTime.listGetDWithInput hcosts hsIdx []
  have hsLen := (ComputableInPolyTime.length_list encBits).comp hedges
  have hdLen := (ComputableInPolyTime.length_list encNat).comp hbounds
  have hvZero : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (List.range p.1.1.1.edges.length).any fun s' =>
          (p.1.1.1.edges.getD ((p.2.1 - 1) / p.1.2.1) []).getD s' false &&
            (List.range p.1.1.1.bounds.length).any fun r =>
              decide ((((decodeVec p.1.1.2 ((p.2.1 - 1) % p.1.2.1)).getD r 0 : ℤ) +
                ((p.1.1.1.costs.getD ((p.2.1 - 1) / p.1.2.1) []).getD s' []).getD r 0) < 0))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hsLen) ?_
    let enc1 := encPair encIn encUnary
    have hbase1 := ComputableInPolyTime.fst encIn encUnary
    have hs'1 := ComputableInPolyTime.snd encIn encUnary
    refine ComputableInPolyTime.bool_and'
      (computableInPolyTime_bitsGetDFalseU.comp ((hedgeRow.comp hbase1).prod hs'1)) ?_
    refine ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.range.comp (hdLen.comp hbase1)) ?_
    have hbase2 := hbase1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hs'2 := hs'1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hr2 := ComputableInPolyTime.snd enc1 encUnary
    have hcr := ComputableInPolyTime.intBin_natCast_unary.comp
      (ComputableInPolyTime.listGetDWithInput (hcVec.comp hbase2) hr2 0)
    have hcost := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hcostRow.comp hbase2) hs'2 []) hr2 0
    exact ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.intBin_add' hcr hcost)
      (ComputableInPolyTime.const (0 : ℤ))
  have hvPos : ComputableInPolyTime
      (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        let sIdx := (p.2.1 - 1) / p.1.2.1
        let cVec := decodeVec p.1.1.2 ((p.2.1 - 1) % p.1.2.1)
        let s' := (p.2.2 - 1) / p.1.2.1
        let c' := (p.2.2 - 1) % p.1.2.1
        (p.1.1.1.edges.getD sIdx []).getD s' false &&
          ((List.range p.1.1.1.bounds.length).all fun r =>
            decide (0 ≤ (cVec.getD r 0 : ℤ) +
              ((p.1.1.1.costs.getD sIdx []).getD s' []).getD r 0)) &&
          (c' == encodeVecCapped p.1.1.2 ((List.range p.1.1.1.bounds.length).map fun r =>
            let nextVal := min ((cVec.getD r 0 : ℤ) +
              ((p.1.1.1.costs.getD sIdx []).getD s' []).getD r 0)
              (p.1.1.1.bounds.getD r 0 : ℤ)
            min (p.1.2.2 + 1) nextVal.toNat) p.1.2.2)) encIn encBool := by
    have hcost_s' := ComputableInPolyTime.listGetDWithInput hcostRow hs' []
    have hall : ComputableInPolyTime
        (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (List.range p.1.1.1.bounds.length).all fun r =>
            decide (0 ≤ ((decodeVec p.1.1.2 ((p.2.1 - 1) % p.1.2.1)).getD r 0 : ℤ) +
              ((p.1.1.1.costs.getD ((p.2.1 - 1) / p.1.2.1) []).getD
                ((p.2.2 - 1) / p.1.2.1) []).getD r 0))
        encIn encBool := by
      refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hdLen) ?_
      have hb := ComputableInPolyTime.fst encIn encUnary
      have hr := ComputableInPolyTime.snd encIn encUnary
      have hcr := ComputableInPolyTime.intBin_natCast_unary.comp
        (ComputableInPolyTime.listGetDWithInput (hcVec.comp hb) hr 0)
      have hcst := ComputableInPolyTime.listGetDWithInput (hcost_s'.comp hb) hr 0
      exact ComputableInPolyTime.intBin_le' (ComputableInPolyTime.const (0 : ℤ))
        (ComputableInPolyTime.intBin_add' hcr hcst)
    have hnextVec : ComputableInPolyTime
        (fun p : ((BoundedCarefulInstance × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (List.range p.1.1.1.bounds.length).map fun r =>
            min (p.1.2.2 + 1)
              (min (((decodeVec p.1.1.2 ((p.2.1 - 1) % p.1.2.1)).getD r 0 : ℤ) +
                ((p.1.1.1.costs.getD ((p.2.1 - 1) / p.1.2.1) []).getD
                  ((p.2.2 - 1) / p.1.2.1) []).getD r 0)
                (p.1.1.1.bounds.getD r 0 : ℤ)).toNat) encIn (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hdLen) ?_
      have hb := ComputableInPolyTime.fst encIn encUnary
      have hr := ComputableInPolyTime.snd encIn encUnary
      have hcr := ComputableInPolyTime.intBin_natCast_unary.comp
        (ComputableInPolyTime.listGetDWithInput (hcVec.comp hb) hr 0)
      have hcst := ComputableInPolyTime.listGetDWithInput (hcost_s'.comp hb) hr 0
      have hsum := ComputableInPolyTime.intBin_add' hcr hcst
      have hbr := ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.listGetDWithInput (hbounds.comp hb) hr 0)
      have hminZ := (ComputableInPolyTime.intBin_le' hsum hbr).ite' hsum hbr
      have hminN := ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.unary_add' (hpad.comp hb) (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.intBin_toNat.comp hminZ)
      exact poly_congr hminN fun ⟨p, r⟩ => by
        dsimp only [Function.comp_apply]
        congr 2
        simp only [decide_eq_true_eq, min_def]
    have henc := computableInPolyTime_encodeVecCapped.comp ((hrad.prod hnextVec).prod hpad)
    exact poly_congr
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (computableInPolyTime_bitsGetDFalseU.comp (hedgeRow.prod hs')) hall)
        (ComputableInPolyTime.unary_beq hc' henc))
      fun _ => rfl
  have hraw := (ComputableInPolyTime.decide_eq' hu (ComputableInPolyTime.const 0)).ite'
    (ComputableInPolyTime.unary_beq hv (ComputableInPolyTime.const 0))
    ((ComputableInPolyTime.decide_eq' hv (ComputableInPolyTime.const 0)).ite' hvZero hvPos)
  exact poly_congr hraw fun p => by
    rw [unfoldEdgeBool_eq]
    dsimp only [Function.comp_apply]
    by_cases h0 : p.2.1 = 0
    · simp [h0]
    · by_cases hv0 : p.2.2 = 0
      · simp [h0, hv0]
      · simp [h0, hv0]

/-- `buildUnfoldingTable` is computable in polynomial time (with `pad` in unary). -/
theorem computableInPolyTime_buildUnfoldingTable :
    ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => buildUnfoldingTable p.1 p.2)
      (encPair encBoundedCarefulInstance encUnary) encTableArena := by
  let encIn := encPair encBoundedCarefulInstance encUnary
  have hinst : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1)
      encIn encBoundedCarefulInstance := ComputableInPolyTime.fst _ _
  have hpad : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hs : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1.edges.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encBits).comp (computableInPolyTime_edges.comp hinst)
  have hp : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1.playerObjs.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encLTLFormula).comp
      (computableInPolyTime_playerObjs.comp hinst)
  have hrad : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ => capBounds p.1.bounds p.2)
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (computableInPolyTime_bounds.comp hinst)
      (ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.unary_add' (hpad.comp (ComputableInPolyTime.fst encIn encNat))
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encIn encNat)
          (ComputableInPolyTime.const 1)))
  have hcCard : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ => radixProd (capBounds p.1.bounds p.2) p.2)
      encIn encUnary := computableInPolyTime_radixProd.comp (hrad.prod hpad)
  have h1sc := ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.unary_mul.comp (hs.prod hcCard))
  have huCard : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        if 1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 ≤ p.2 then
          1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2
        else 0) encIn encUnary :=
    poly_congr
      ((ComputableInPolyTime.unary_le.comp (h1sc.prod hpad)).ite' h1sc
        (ComputableInPolyTime.const 0))
      fun p => by simp [Function.comp_apply]
  have hinitIdx : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        1 + min p.2 p.1.initState * radixProd (capBounds p.1.bounds p.2) p.2) encIn encUnary :=
    poly_congr
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.binary_min_unary' hpad
            (computableInPolyTime_initState.comp hinst)).prod hcCard)))
      fun _ => rfl
  have howners : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        (List.range (if 1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 ≤ p.2 then
            1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 else 0)).map fun u =>
          if u = 0 then 0
          else min p.1.playerObjs.length
            (p.1.ownerList.getD ((u - 1) / radixProd (capBounds p.1.bounds p.2) p.2) 0))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp huCard) ?_
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hu := ComputableInPolyTime.snd encIn encUnary
    have hsIdx := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_sub.comp (hu.prod (ComputableInPolyTime.const 1)))
      (hcCard.comp hb)
    have hownN := ComputableInPolyTime.listGetDWithInput
      ((computableInPolyTime_ownerList.comp hinst).comp hb) hsIdx 0
    exact poly_congr
      ((ComputableInPolyTime.decide_eq' hu (ComputableInPolyTime.const 0)).ite'
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.binary_min_unary' (hp.comp hb) hownN))
      fun ⟨_, _⟩ => by simp [Function.comp_apply]
  have hedges : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        let uCard := if 1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 ≤ p.2 then
          1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 else 0
        (List.range uCard).map fun u =>
          (List.range uCard).map fun v =>
            unfoldEdgeBool p.1 (capBounds p.1.bounds p.2)
              (radixProd (capBounds p.1.bounds p.2) p.2) p.2 u v)
      encIn (encList encBits) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp huCard) ?_
    let enc1 := encPair encIn encUnary
    have huCard1 := huCard.comp (ComputableInPolyTime.fst encIn encUnary)
    refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp huCard1) ?_
    have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have hu2 := (ComputableInPolyTime.snd encIn encUnary).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have hv2 := ComputableInPolyTime.snd enc1 encUnary
    exact poly_congr
      (computableInPolyTime_unfoldEdgeBool.comp
        ((((hinst.comp hbase).prod (hrad.comp hbase)).prod
          ((hcCard.comp hbase).prod (hpad.comp hbase))).prod (hu2.prod hv2)))
      fun _ => rfl
  have hlabels : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        let uCard := if 1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 ≤ p.2 then
          1 + p.1.edges.length * radixProd (capBounds p.1.bounds p.2) p.2 else 0
        (List.range uCard).map fun u =>
          if u = 0 then [botAP p.1]
          else p.1.labels.getD ((u - 1) / radixProd (capBounds p.1.bounds p.2) p.2) [])
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp huCard) ?_
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hu := ComputableInPolyTime.snd encIn encUnary
    have hsIdx := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_sub.comp (hu.prod (ComputableInPolyTime.const 1)))
      (hcCard.comp hb)
    have hbotSing := (ComputableInPolyTime.cons encNat).comp
      (((computableInPolyTime_botAP.comp hinst).comp hb).prod (ComputableInPolyTime.const []))
    have hlbl := ComputableInPolyTime.listGetDWithInput
      ((computableInPolyTime_labels.comp hinst).comp hb) hsIdx []
    exact poly_congr
      ((ComputableInPolyTime.decide_eq' hu (ComputableInPolyTime.const 0)).ite' hbotSing hlbl)
      fun ⟨_, _⟩ => by simp [Function.comp_apply]
  exact poly_congr
    (huCard.prod (hinitIdx.prod (howners.prod (hedges.prod hlabels))))
    fun ⟨inst, pad⟩ => by rw [buildUnfoldingTable_eq]

end Papers.arxiv_2207_09707
