module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PH.Closure
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import Papers.arxiv_2601_12361.QFEval
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Hierarchy Upper Bounds for Hyper²LTL on Finite Structures (Section 5)

This module proves the polynomial-hierarchy upper bounds of Section 5 of Finkbeiner, Frenkel, and
Rohde (`arXiv:2601.12361`):

* **Observation `proofs:hatvarphi` (class transfer)**: `mcHyper2Tree_dual_mem_PiP` and
  `mcHyper2Acyclic_dual_iff`.
* **Bounded-quantifier closure of `Σ^p_k` and `Π^p_k`**: `forall_lt_mem_SigmaP`,
  `forall_lt_mem_PiP`, `exists_lt_mem_SigmaP`, `exists_lt_mem_PiP` via `splitN`.
* **Lemma `proofs:hierarchycomplete:lowerboundgen`** (`main.tex:603-653`):
  `finModelSat_sigmaK_mem_SigmaP` and `finModelSat_piK_mem_PiP` — deciding `Π, Δ ⊨_T φ` for a
  finite list of stuttering traces `T` is in `Σ^p_{k+1}` (resp. `Π^p_{k+1}`) for `Σ_k`-Hyper²LTL
  (resp. `Π_k`-Hyper²LTL).
* **Corollary `proofs:hierarchycomplete:lowerbound`** (`main.tex:659-664`):
  `mcHyper2Tree_sigmaK_mem_SigmaP` and `mcHyper2Tree_piK_mem_PiP`.
* **Corollary `proofs:hierarchycomplete:pspace`** (`main.tex:666-668`):
  `mcHyper2Tree_mem_PSPACE`.

## Main definitions

* `splitN`: extracts the `i`-th copy of each alternating certificate block from `m`-fold parallel
  blocks.
* `FinModelState`, `encFinModelState`, `finSetOfMask`, `setEnvOfFin`, `finModelSat`: finite-trace
  model-checking state and satisfaction language for Lemma `proofs:hierarchycomplete:lowerboundgen`.

## Main results

* `alternation_splitN`, `forall_lt_mem_SigmaP`, `forall_lt_mem_PiP`, `exists_lt_mem_SigmaP`,
  `exists_lt_mem_PiP`: bounded polynomial universal and existential quantifier closure of every
  level of the polynomial hierarchy.
* `finModelSat_sigmaK_mem_SigmaP`, `finModelSat_piK_mem_PiP`:
  **Lemma `proofs:hierarchycomplete:lowerboundgen`**.
* `mcHyper2Tree_sigmaK_mem_SigmaP`, `mcHyper2Tree_piK_mem_PiP`:
  **Corollary `proofs:hierarchycomplete:lowerbound`**.
* `mcHyper2Tree_mem_PSPACE`: **Corollary `proofs:hierarchycomplete:pspace`**.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Bounded Universal and Existential Closure of `Σ^p_k` and `Π^p_k` -/

/-- Extract the `i`-th parallel certificate across alternating blocks of lengths `m * l` (`l ∈ ls`).
At block `l`, slice `w` at offset `i * l` of length `l`, then advance `w` by `m * l`. -/
@[expose]
def splitN (m : ℕ) : List ℕ → List Bool → ℕ → List Bool
  | [], _, _ => []
  | l :: ls, w, i => ((w.drop (i * l)).take l) ++ splitN m ls (w.drop (m * l)) i

private theorem splitN_append {m l i : ℕ} (hi : i < m) (ls : List ℕ)
    {u : List Bool} (hu : u.length = m * l) (v : List Bool) :
    splitN m (l :: ls) (u ++ v) i = (u.drop (i * l)).take l ++ splitN m ls v i := by
  have hle1 : i * l ≤ u.length := by
    rw [hu]; exact Nat.mul_le_mul_right l (Nat.le_of_lt hi)
  have hle2 : l ≤ (u.drop (i * l)).length := by
    rw [List.length_drop, hu]
    have hmul : (i + 1) * l ≤ m * l := Nat.mul_le_mul_right l hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  simp only [splitN, List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2,
    List.drop_left' hu]

private theorem length_flatMap_range_const {m l : ℕ} (f : ℕ → List Bool)
    (hf : ∀ i < m, (f i).length = l) :
    ((List.range m).flatMap f).length = m * l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), Nat.succ_mul]

private theorem take_drop_flatMap_range {m l i : ℕ} (hi : i < m) (f : ℕ → List Bool)
    (hf : ∀ j < m, (f j).length = l) :
    (((List.range m).flatMap f).drop (i * l)).take l = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hplen : ((List.range m).flatMap f).length = m * l :=
      length_flatMap_range_const f (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have hle1 : i * l ≤ ((List.range m).flatMap f).length := by
        rw [hplen]; exact Nat.mul_le_mul_right l (Nat.le_of_lt hlt)
      have hle2 : l ≤ (((List.range m).flatMap f).drop (i * l)).length := by
        rw [List.length_drop, hplen]
        have hmul : (i + 1) * l ≤ m * l := Nat.mul_le_mul_right l hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      rw [List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2]
      exact ih hlt (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    · rw [List.drop_left' hplen, List.take_of_length_le (hf i (Nat.lt_succ_self i)).le]

/-- **Parallel block Skolemization for alternating quantifiers**: quantifying universally over
`i < m` outside `Alternation q ls (P i)` is equivalent to running `Alternation q (ls.map (m * ·))`
with `m` parallel copies of each block. -/
theorem alternation_splitN (m : ℕ) (ls : List ℕ) (q : Bool) (P : ℕ → List Bool → Prop) :
    Alternation q (ls.map (m * ·)) (fun w ↦ ∀ i < m, P i (splitN m ls w i)) ↔
      ∀ i < m, Alternation q ls (P i) := by
  induction ls generalizing q P with
  | nil => simp [splitN]
  | cons l ls ih =>
    have hstep (u : List Bool) (hu : u.length = m * l) (r : Bool) :
        Alternation r (ls.map (m * ·))
          (fun v ↦ ∀ i < m, P i (splitN m (l :: ls) (u ++ v) i)) ↔
        ∀ i < m, Alternation r ls (fun v ↦ P i ((u.drop (i * l)).take l ++ v)) := by
      refine (alternation_congr fun v ↦ forall₂_congr fun i hi ↦ ?_).trans
        (ih r (fun i v ↦ P i ((u.drop (i * l)).take l ++ v)))
      rw [splitN_append hi ls hu v]
    simp only [List.map_cons]
    cases q
    · simp only [alternation_false_cons]
      constructor
      · intro h i hi ui hui
        let u := List.replicate (i * l) false ++ ui ++ List.replicate ((m - 1 - i) * l) false
        have hu_len : u.length = m * l := by
          simp only [u, List.length_append, List.length_replicate, hui]
          have : i + 1 + (m - 1 - i) = m := by omega
          calc
            i * l + l + (m - 1 - i) * l = (i + 1 + (m - 1 - i)) * l := by ring
            _ = m * l := by rw [this]
        have hu_slice : (u.drop (i * l)).take l = ui := by
          dsimp only [u]
          rw [List.append_assoc, List.drop_left' (List.length_replicate ..),
            List.take_append_of_le_length hui.ge, List.take_of_length_le hui.le]
        simpa only [hu_slice] using (hstep u hu_len true).mp (h u hu_len) i hi
      · intro h u hu
        rw [hstep u hu true]
        intro i hi
        have hslice_len : ((u.drop (i * l)).take l).length = l := by
          rw [List.length_take, List.length_drop, hu]
          have hmul : (i + 1) * l ≤ m * l := Nat.mul_le_mul_right l hi
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        exact h i hi _ hslice_len
    · simp only [alternation_true_cons]
      constructor
      · rintro ⟨u, hu, h⟩ i hi
        have hslice_len : ((u.drop (i * l)).take l).length = l := by
          rw [List.length_take, List.length_drop, hu]
          have hmul : (i + 1) * l ≤ m * l := Nat.mul_le_mul_right l hi
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        exact ⟨(u.drop (i * l)).take l, hslice_len, (hstep u hu false).mp h i hi⟩
      · intro h
        classical
        let f : ℕ → List Bool := fun i ↦
          if hi : i < m then Classical.choose (h i hi) else List.replicate l false
        have hf_len : ∀ i < m, (f i).length = l := fun i hi ↦ by
          simp only [f, hi, ↓reduceDIte]
          exact (Classical.choose_spec (h i hi)).1
        let u := (List.range m).flatMap f
        have hu_len : u.length = m * l := length_flatMap_range_const f hf_len
        refine ⟨u, hu_len, (hstep u hu_len false).mpr fun i hi ↦ ?_⟩
        rw [take_drop_flatMap_range hi f hf_len]
        simp only [f, hi, ↓reduceDIte]
        exact (Classical.choose_spec (h i hi)).2

private theorem computableInPolyTime_splitN {γ : Type} {encIn : γ ↪ List Bool}
    (ps : List (Polynomial ℕ)) {M N I : γ → ℕ} {W : γ → List Bool}
    (hM : ComputableInPolyTime M encIn encUnary)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hI : ComputableInPolyTime I encIn encUnary)
    (hW : ComputableInPolyTime W encIn encBits) :
    ComputableInPolyTime
      (fun x ↦ splitN (M x) (ps.map fun p ↦ p.eval (N x)) (W x) (I x))
      encIn encBits := by
  induction ps generalizing W with
  | nil => exact ComputableInPolyTime.const []
  | cons p ps ih =>
    have hL : ComputableInPolyTime (fun x ↦ p.eval (N x)) encIn encUnary :=
      (ComputableInPolyTime.unary_eval p).comp hN
    have hIL : ComputableInPolyTime (fun x ↦ I x * p.eval (N x)) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp (hI.prod hL)
    have hML : ComputableInPolyTime (fun x ↦ M x * p.eval (N x)) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp (hM.prod hL)
    have hHead := (hW.bitsDropWithInput hIL).bitsTakeWithInput hL
    have hTail := ih (hW.bitsDropWithInput hML)
    exact (hHead.bitsAppend hTail).of_enc_eq fun x ↦ by
      simp only [List.map_cons, splitN]

private theorem exists_forall_lt_verifier {α : Type} {enc : α ↪ List Bool} {k : ℕ} {q : Bool}
    {M : α → ℕ} (hM : ComputableInPolyTime M enc encUnary)
    {C : Set (α × ℕ)}
    (hC : ∃ (ps : List (Polynomial ℕ)) (V : (α × ℕ) × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encPair (encPair enc encUnary) encBits) encBool ∧
      IsAlternatingVerifier (encPair enc encUnary) q ps V C) :
    ∃ (ps : List (Polynomial ℕ)) (V : α × List Bool → Bool),
      ps.length = k ∧
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      IsAlternatingVerifier enc q ps V { a | ∀ i < M a, (a, i) ∈ C } := by
  obtain ⟨ps, V, hps, hV, hCV⟩ := hC
  obtain ⟨qM, hqM⟩ := hM.polyBounded.exists_polynomial
  let qPair : Polynomial ℕ := 2 * Polynomial.X + 1 + qM
  have hPair_le : ∀ a, ∀ i < M a,
      (encPair enc encUnary (a, i)).length ≤ qPair.eval (enc a).length := by
    intro a i hi
    have hleM : i ≤ qM.eval (enc a).length := (Nat.le_of_lt hi).trans (hqM a)
    simp only [length_encPair, encUnary_apply, List.length_replicate, qPair, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    omega
  let ps1 : List (Polynomial ℕ) := ps.map (·.comp qPair)
  let ps' : List (Polynomial ℕ) := ps1.map (qM * ·)
  let encAW := encPair enc encBits
  let V' : α × List Bool → Bool := fun x ↦
    let n := (enc x.1).length
    (List.range (M x.1)).all fun i ↦
      V ((x.1, i),
        truncateBlocks ps (encPair enc encUnary (x.1, i)).length (qPair.eval n)
          (splitN (qM.eval n) (ps1.map (·.eval n)) x.2 i))
  refine ⟨ps', V', by simp [ps', ps1, hps], ?_, fun a ↦ ?_⟩
  · have hA : ComputableInPolyTime (fun x : α × List Bool ↦ x.1) encAW enc :=
      ComputableInPolyTime.fst enc encBits
    have hW : ComputableInPolyTime (fun x : α × List Bool ↦ x.2) encAW encBits :=
      ComputableInPolyTime.snd enc encBits
    have hList : ComputableInPolyTime (fun x : α × List Bool ↦ List.range (M x.1))
        encAW (encList encUnary) :=
      ComputableInPolyTime.unary_range' (hM.comp hA)
    refine ComputableInPolyTime.allWithInput hList ?_
    let encIn := encPair encAW encUnary
    have hX := ComputableInPolyTime.fst encAW encUnary
    have hI := ComputableInPolyTime.snd encAW encUnary
    have hA' := hA.comp hX
    have hW' := hW.comp hX
    have hN' : ComputableInPolyTime (fun p : (α × List Bool) × ℕ ↦ (enc p.1.1).length)
        encIn encUnary := (ComputableInPolyTime.encoding_length enc).comp hA'
    have hPairLen : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ ↦ (encPair enc encUnary (p.1.1, p.2)).length)
        encIn encUnary :=
      (ComputableInPolyTime.encoding_length (encPair enc encUnary)).comp (hA'.prod hI)
    have hQPair : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ ↦ qPair.eval (enc p.1.1).length) encIn encUnary :=
      (ComputableInPolyTime.unary_eval qPair).comp hN'
    have hQM : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ ↦ qM.eval (enc p.1.1).length) encIn encUnary :=
      (ComputableInPolyTime.unary_eval qM).comp hN'
    have hSplit := computableInPolyTime_splitN ps1 hQM hN' hI hW'
    have hTrunc := computableInPolyTime_truncateBlocks ps hPairLen hQPair hSplit
    exact hV.comp ((hA'.prod hI).prod hTrunc)
  · set n := (enc a).length
    have hmap : ps'.map (·.eval n) = (ps1.map (·.eval n)).map (qM.eval n * ·) := by
      simp [ps', List.map_map, Function.comp_def]
    simp only [Set.mem_ofPred_eq, hmap]
    have hV'_iff : ∀ w, V' (a, w) = true ↔
        ∀ i < qM.eval n,
          i < M a →
            V ((a, i),
              truncateBlocks ps (encPair enc encUnary (a, i)).length (qPair.eval n)
                (splitN (qM.eval n) (ps1.map (·.eval n)) w i)) = true := by
      intro w
      simp only [V', List.all_eq_true, List.mem_range]
      exact ⟨fun h i _ hiM ↦ h i hiM, fun h i hiM ↦ h i (lt_of_lt_of_le hiM (hqM a)) hiM⟩
    rw [alternation_congr hV'_iff,
      alternation_splitN (qM.eval n) (ps1.map (·.eval n)) q
        (fun i u ↦ i < M a →
          V ((a, i), truncateBlocks ps (encPair enc encUnary (a, i)).length (qPair.eval n) u) =
            true)]
    constructor
    · intro h i hiQ
      by_cases hiM : i < M a
      · have h1 := (hCV (a, i)).mp (h i hiM)
        have h2 := (alternation_truncateBlocks (hPair_le a i hiM)).mpr h1
        have hps1 : ps1.map (·.eval n) = ps.map (fun p ↦ p.eval (qPair.eval n)) := by
          simp [ps1, List.map_map, Function.comp_def, Polynomial.eval_comp]
        rw [← hps1] at h2
        exact h2.mono fun _ hu _ ↦ hu
      · exact ((alternation_const (p := True)).mpr trivial).mono fun _ _ hcontra ↦
          absurd hcontra hiM
    · intro h i hiM
      rw [hCV (a, i)]
      have hiQ : i < qM.eval n := lt_of_lt_of_le hiM (hqM a)
      have h1 := h i hiQ
      have h2 : Alternation q (ps1.map (·.eval n))
          (fun u ↦ V ((a, i),
            truncateBlocks ps (encPair enc encUnary (a, i)).length (qPair.eval n) u) = true) :=
        h1.mono fun u hu ↦ hu hiM
      have hps1 : ps1.map (·.eval n) = ps.map (fun p ↦ p.eval (qPair.eval n)) := by
        simp [ps1, List.map_map, Function.comp_def, Polynomial.eval_comp]
      rw [hps1] at h2
      exact (alternation_truncateBlocks (hPair_le a i hiM)).mp h2

/-- `Σ^p_k` is closed under polynomially bounded universal quantification (via `splitN`). -/
theorem forall_lt_mem_SigmaP {α : Type} {enc : α ↪ List Bool} {k : ℕ} {M : α → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) {C : Set (α × ℕ)}
    (hC : C ∈ SigmaP k (encPair enc encUnary)) :
    { a | ∀ i < M a, (a, i) ∈ C } ∈ SigmaP k enc :=
  exists_forall_lt_verifier hM hC

/-- `Π^p_k` is closed under polynomially bounded universal quantification (via `splitN`). -/
theorem forall_lt_mem_PiP {α : Type} {enc : α ↪ List Bool} {k : ℕ} {M : α → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) {C : Set (α × ℕ)}
    (hC : C ∈ PiP k (encPair enc encUnary)) :
    { a | ∀ i < M a, (a, i) ∈ C } ∈ PiP k enc :=
  exists_forall_lt_verifier hM hC

/-- `Σ^p_k` is closed under polynomially bounded existential quantification (by duality). -/
theorem exists_lt_mem_SigmaP {α : Type} {enc : α ↪ List Bool} {k : ℕ} {M : α → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) {C : Set (α × ℕ)}
    (hC : C ∈ SigmaP k (encPair enc encUnary)) :
    { a | ∃ i < M a, (a, i) ∈ C } ∈ SigmaP k enc := by
  have hcompl := forall_lt_mem_PiP hM (compl_mem_PiP_of_mem_SigmaP hC)
  convert compl_mem_SigmaP_of_mem_PiP hcompl using 1
  ext a
  simp

/-- `Π^p_k` is closed under polynomially bounded existential quantification (by duality). -/
theorem exists_lt_mem_PiP {α : Type} {enc : α ↪ List Bool} {k : ℕ} {M : α → ℕ}
    (hM : ComputableInPolyTime M enc encUnary) {C : Set (α × ℕ)}
    (hC : C ∈ PiP k (encPair enc encUnary)) :
    { a | ∃ i < M a, (a, i) ∈ C } ∈ PiP k enc := by
  have hcompl := forall_lt_mem_SigmaP hM (compl_mem_SigmaP_of_mem_PiP hC)
  convert compl_mem_PiP_of_mem_SigmaP hcompl using 1
  ext a
  simp

/-! ### Finite-Trace State and Lemma `proofs:hierarchycomplete:lowerboundgen` -/

/-- Finite-trace model-checking state `(T, sets, assign)` for Lemma
`proofs:hierarchycomplete:lowerboundgen`: a finite list of stuttering traces `T`, a trace-set
environment `sets` mapping set variables `X` to Boolean membership masks over `T`, and a trace
assignment `assign` mapping trace variables `π` to indices into `T`. -/
abbrev FinModelState : Type :=
  List FinTrace × List (ℕ × List Bool) × List (ℕ × ℕ)

/-- Canonical binary encoding of `FinModelState`. -/
@[expose]
def encFinModelState : FinModelState ↪ List Bool :=
  encPair (encList encFinTrace)
    (encPair (encList (encPair encNat encBits)) (encList (encPair encNat encNat)))

/-- The set of infinite stuttering traces generated by a finite list of `FinTrace`s. -/
@[expose]
def finTraceSet (T : List FinTrace) : Set Trace :=
  { t | ∃ w ∈ T, t = w.toTrace }

/-- The trace set represented by a Boolean mask over `T`. -/
@[expose]
def finSetOfMask (T : List FinTrace) (mask : List Bool) : Set Trace :=
  { t | ∃ (i : ℕ) (hi : i < T.length), mask.getD i false = true ∧ t = (T[i]'hi).toTrace }

/-- Boolean membership predicate of index `i` in set variable `X` under mask environment `sets`,
defaulting `globalSetVar` to `true` and all other unbound set variables to `false`. -/
@[expose]
def memMask (sets : List (ℕ × List Bool)) (X i : ℕ) : Bool :=
  sets.reverse.foldl
    (fun acc p ↦ if decide (p.1 = X) then ((p.2.drop i).take 1 == [true]) else acc)
    (decide (X = globalSetVar))

/-- Trace-set assignment `Δ` decoded from a mask environment `sets` over `T`. -/
@[expose]
def setEnvOfFin (T : List FinTrace) (sets : List (ℕ × List Bool)) (X : ℕ) : Set Trace :=
  { t | ∃ (i : ℕ) (hi : i < T.length), memMask sets X i = true ∧ t = (T[i]'hi).toTrace }

private theorem take_one_drop_beq_true (mask : List Bool) (i : ℕ) :
    ((mask.drop i).take 1 == [true]) = mask.getD i false := by
  by_cases hi : i < mask.length
  · have hdrop : (mask.drop i).take 1 = [mask[i]'hi] := by
      rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    rw [hdrop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    cases mask[i]'hi <;> decide
  · have hdrop : mask.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.take_nil, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- Membership in `memMask` under the empty mask list. -/
theorem memMask_nil (X i : ℕ) : memMask [] X i = decide (X = globalSetVar) := rfl

private theorem memMask_cons (Y : ℕ) (mask : List Bool) (sets : List (ℕ × List Bool)) (X i : ℕ) :
    memMask ((Y, mask) :: sets) X i =
      if Y = X then mask.getD i false else memMask sets X i := by
  simp only [memMask, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
    take_one_drop_beq_true, decide_eq_true_eq]

/-- Under the empty mask list, `setEnvOfFin T []` equals `Formula.initSetEnv (finTraceSet T)`. -/
theorem setEnvOfFin_nil (T : List FinTrace) :
    setEnvOfFin T [] = Formula.initSetEnv (finTraceSet T) := by
  funext X
  ext t
  simp only [setEnvOfFin, memMask_nil, Formula.initSetEnv_apply, finTraceSet, Set.mem_ofPred_eq,
    decide_eq_true_eq]
  split_ifs with hX
  · constructor
    · rintro ⟨i, hi, _, rfl⟩
      exact ⟨T[i]'hi, List.getElem_mem hi, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ⟨i, hi, hX, rfl⟩
  · constructor
    · rintro ⟨_, _, h, _⟩; exact absurd h hX
    · intro h; cases h

private theorem setEnvOfFin_cons (T : List FinTrace) (Y : ℕ) (mask : List Bool)
    (sets : List (ℕ × List Bool)) :
    setEnvOfFin T ((Y, mask) :: sets) =
      Function.update (setEnvOfFin T sets) Y (finSetOfMask T mask) := by
  funext X
  ext t
  by_cases hXY : X = Y
  · subst hXY
    simp only [setEnvOfFin, finSetOfMask, Function.update_self, memMask_cons, ↓reduceIte,
      Set.mem_ofPred_eq]
  · have hYX : Y ≠ X := Ne.symm hXY
    simp only [setEnvOfFin, Function.update_of_ne hXY, memMask_cons, hYX, ↓reduceIte,
      Set.mem_ofPred_eq]

private theorem finSetOfMask_subset (T : List FinTrace) (mask : List Bool) :
    finSetOfMask T mask ⊆ finTraceSet T := by
  rintro t ⟨i, hi, _, rfl⟩
  exact ⟨T[i]'hi, List.getElem_mem hi, rfl⟩

private theorem exists_mask_of_subset (T : List FinTrace) {A : Set Trace}
    (hA : A ⊆ finTraceSet T) :
    ∃ mask : List Bool, mask.length = T.length ∧ finSetOfMask T mask = A := by
  classical
  let mask : List Bool := (List.range T.length).map fun i ↦ decide ((T.getD i []).toTrace ∈ A)
  refine ⟨mask, by simp [mask], ?_⟩
  ext t
  simp only [finSetOfMask, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, hbit, rfl⟩
    have hget : mask.getD i false = decide ((T[i]'hi).toTrace ∈ A) := by
      simp [mask, List.getD_eq_getElem?_getD, hi]
    rw [hget, decide_eq_true_eq] at hbit
    exact hbit
  · intro ht
    obtain ⟨w, hw, rfl⟩ := hA ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨i, hi, ?_, rfl⟩
    simp [mask, List.getD_eq_getElem?_getD, hi, ht]

private theorem envOfFin_finTracesEnv_cons (T : List FinTrace) (π i : ℕ) (hi : i < T.length)
    (assign : List (ℕ × ℕ)) :
    envOfFin (finTracesEnv T ((π, i) :: assign)) =
      Function.update (envOfFin (finTracesEnv T assign)) π (T[i]'hi).toTrace := by
  simp only [finTracesEnv_cons, envOfFin_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

private theorem computableInPolyTime_memMask (X : ℕ) :
    ComputableInPolyTime
      (fun p : FinModelState × ℕ ↦ memMask p.1.2.1 X p.2)
      (encPair encFinModelState encUnary) encBool := by
  let encIn := encPair encFinModelState encUnary
  let encElem := encPair encNat encBits
  have hS := ComputableInPolyTime.fst encFinModelState encUnary
  have hI := ComputableInPolyTime.snd encFinModelState encUnary
  have hSets : ComputableInPolyTime (fun p : FinModelState × ℕ ↦ p.1.2.1)
      encIn (encList encElem) :=
    (ComputableInPolyTime.fst (encList encElem) (encList (encPair encNat encNat))).comp
      ((ComputableInPolyTime.snd (encList encFinTrace) _).comp hS)
  have hRev : ComputableInPolyTime (fun p : FinModelState × ℕ ↦ p.1.2.1.reverse)
      encIn (encList encElem) :=
    (ComputableInPolyTime.listReverse encElem).comp hSets
  let stepFn : ℕ → Bool → (ℕ × List Bool) → Bool :=
    fun i acc p ↦ if decide (p.1 = X) then ((p.2.drop i).take 1 == [true]) else acc
  have hStep : ComputableInPolyTime
      (fun q : (ℕ × Bool) × (ℕ × List Bool) ↦ stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBool) encElem) encBool := by
    let encQ := encPair (encPair encUnary encBool) encElem
    have hIAcc := ComputableInPolyTime.fst (encPair encUnary encBool) encElem
    have hEl := ComputableInPolyTime.snd (encPair encUnary encBool) encElem
    have hI' := (ComputableInPolyTime.fst encUnary encBool).comp hIAcc
    have hAcc := (ComputableInPolyTime.snd encUnary encBool).comp hIAcc
    have hKey := (ComputableInPolyTime.fst encNat encBits).comp hEl
    have hMask := (ComputableInPolyTime.snd encNat encBits).comp hEl
    have hBit : ComputableInPolyTime
        (fun q : (ℕ × Bool) × (ℕ × List Bool) ↦ ((q.2.2.drop q.1.1).take 1 == [true]))
        encQ encBool :=
      (ComputableInPolyTime.decide_eq'
        ((hMask.bitsDropWithInput hI').bitsTakeWithInput (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const [true])).of_enc_eq fun q ↦
          congrArg encBool (by rw [Bool.eq_iff_iff]; simp)
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.decide_eq' hKey (ComputableInPolyTime.const X))
      hBit hAcc).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.foldlWith
    (encA := encElem) (encB := encBool) (encL := encList encElem) (encP := encUnary)
    (par := Prod.snd) (list := fun p ↦ p.1.2.1.reverse)
    (init := fun _ ↦ decide (X = globalSetVar)) (step := stepFn)
    hI hRev (ComputableInPolyTime.const (decide (X = globalSetVar))) hStep
    (B := fun _ ↦ 1) (PolyBounded.const 1)
    (fun _ _ _ ↦ by simp [encBool_apply])

/-- Satisfaction language for Lemma `proofs:hierarchycomplete:lowerboundgen`: the finite-trace
states `(T, sets, assign)` satisfying `φ`. -/
@[expose]
def finModelSat (φ : Formula) : Set FinModelState :=
  { s | Formula.satisfies (finTraceSet s.1)
          (envOfFin (finTracesEnv s.1 s.2.2)) (setEnvOfFin s.1 s.2.1) φ }

/-- Membership characterization for `finModelSat`. -/
theorem mem_finModelSat_iff (φ : Formula) (s : FinModelState) :
    s ∈ finModelSat φ ↔
      Formula.satisfies (finTraceSet s.1)
        (envOfFin (finTracesEnv s.1 s.2.2)) (setEnvOfFin s.1 s.2.1) φ := Iff.rfl

/-- Alternation-level bound helper: `φ` fits inside level `(k, b)` (i.e. `Σ^p_{k+1}` when
`b = true` and `Π^p_{k+1}` when `b = false`), including purely first-order formulas. -/
private def BoundedSO (k : ℕ) (b : Bool) (φ : Formula) : Prop :=
  φ.outermostSO = none ∨
  (φ.outermostSO = some b ∧ φ.soAlternations ≤ k) ∨
  (φ.outermostSO = some (!b) ∧ φ.soAlternations < k)

private theorem boundedSO_dual_iff (k : ℕ) (b : Bool) (φ : Formula) :
    BoundedSO k b φ.dual ↔ BoundedSO k (!b) φ := by
  simp only [BoundedSO, Formula.outermostSO_dual, Formula.soAlternations_dual, Bool.not_not]
  cases h : φ.outermostSO with
  | none => simp
  | some c => cases b <;> cases c <;> simp

private theorem boundedSO_existsSet_body {k : ℕ} {X : ℕ} {φ : Formula}
    (h : BoundedSO k true (.existsSet X φ)) : BoundedSO k true φ := by
  have hhead : (Formula.existsSet X φ).outermostSO = some true := rfl
  rcases h with hnone | ⟨_, halt⟩ | ⟨hneg, _⟩
  · rw [hhead] at hnone; cases hnone
  · cases hq : φ.soQuantifiers with
    | nil => left; simp [Formula.outermostSO_eq, hq]
    | cons b bs =>
      have halt' : (if true ≠ b then 1 else 0) + Formula.countAlternations (b :: bs) ≤ k := by
        simpa [Formula.soAlternations_eq, Formula.soQuantifiers_existsSet, hq,
          Formula.countAlternations_cons_cons] using halt
      cases b
      · right; right
        refine ⟨by simp [Formula.outermostSO_eq, hq], ?_⟩
        simp only [Formula.soAlternations_eq, hq]
        simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte] at halt'
        omega
      · right; left
        refine ⟨by simp [Formula.outermostSO_eq, hq], ?_⟩
        simp only [Formula.soAlternations_eq, hq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at halt'
        exact halt'
  · rw [hhead] at hneg; cases hneg

private theorem mem_SigmaP_of_mem_P {α : Type} {enc : α ↪ List Bool} {k : ℕ} {A : Set α}
    (hA : A ∈ P enc) : A ∈ SigmaP k enc := by
  have h0 : A ∈ SigmaP 0 enc := by rwa [SigmaP_zero]
  exact SigmaP_mono (Nat.zero_le k) h0

private theorem mem_PiP_of_mem_P {α : Type} {enc : α ↪ List Bool} {k : ℕ} {A : Set α}
    (hA : A ∈ P enc) : A ∈ PiP k enc := by
  have h0 : A ∈ PiP 0 enc := by rwa [PiP_zero]
  exact PiP_mono (Nat.zero_le k) h0

private theorem finModelSat_boundedSO_mem_SigmaP :
    ∀ (k : ℕ) (φ : Formula), BoundedSO k true φ →
      finModelSat φ ∈ SigmaP (k + 1) encFinModelState := by
  intro k
  induction k with
  | zero =>
    intro φ hφ
    induction φ with
    | qf ψ =>
      have hP : finModelSat (.qf ψ) ∈ P encFinModelState := by
        have hT := ComputableInPolyTime.fst (encList encFinTrace)
          (encPair (encList (encPair encNat encBits)) (encList (encPair encNat encNat)))
        have hA := (ComputableInPolyTime.snd (encList (encPair encNat encBits))
          (encList (encPair encNat encNat))).comp
            (ComputableInPolyTime.snd (encList encFinTrace) _)
        have hEnv : ComputableInPolyTime
            (fun s : FinModelState ↦ finTracesEnv s.1 s.2.2)
            encFinModelState (encList (encPair encNat encFinTrace)) := by
          refine ComputableInPolyTime.mapWithInput hA ?_
          have hIn := ComputableInPolyTime.fst encFinModelState (encPair encNat encNat)
          have hKV := ComputableInPolyTime.snd encFinModelState (encPair encNat encNat)
          have hVar := (ComputableInPolyTime.fst encNat encNat).comp hKV
          have hIdx := (ComputableInPolyTime.snd encNat encNat).comp hKV
          exact hVar.prod
            (ComputableInPolyTime.listGetD_binary (encA := encFinTrace) [] (hT.comp hIn) hIdx)
        let evalFn : List (ℕ × FinTrace) × QFFormula → Bool := fun p ↦ evalQFAuto p.1 p.2
        let inpFn : FinModelState → List (ℕ × FinTrace) × QFFormula :=
          fun s ↦ (finTracesEnv s.1 s.2.2, ψ)
        refine ⟨evalFn ∘ inpFn,
          computableInPolyTime_evalQFAuto.comp (hEnv.prod (ComputableInPolyTime.const ψ)),
          fun s ↦ ?_⟩
        simp only [finModelSat, Formula.satisfies_qf, Set.mem_ofPred_eq, Function.comp_apply,
          evalFn, inpFn, evalQFAuto_eq_true_iff]
      exact mem_SigmaP_of_mem_P hP
    | forallTrace π X φ ih =>
      have hbody : BoundedSO 0 true φ := hφ
      have hsub := ih hbody
      have hM : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C1 : Set (FinModelState × ℕ) := { p | memMask p.1.2.1 X p.2 = false }
      let C2 : Set (FinModelState × ℕ) :=
        { p | (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2) ∈ finModelSat φ }
      have hC1 : C1 ∈ SigmaP 1 (encPair encFinModelState encUnary) :=
        mem_SigmaP_of_mem_P ⟨fun p ↦ !memMask p.1.2.1 X p.2,
          ComputableInPolyTime.bool_not.comp (computableInPolyTime_memMask X),
          fun p ↦ by simp [C1]⟩
      have hC2 : C2 ∈ SigmaP 1 (encPair encFinModelState encUnary) := by
        have hred : PolyTimeReducible (encPair encFinModelState encUnary) encFinModelState
            C2 (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encUnary
          have hI := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encFinModelState encUnary)
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod (hSets.prod
            (ComputableInPolyTime.cons' ((ComputableInPolyTime.const π).prod hI) hA))
        exact hred.mem_SigmaP hsub
      have hall := forall_lt_mem_SigmaP hM (union_mem_SigmaP hC1 hC2)
      convert hall using 1
      ext s
      simp only [finModelSat, Formula.satisfies_forallTrace, setEnvOfFin, C1, C2, Set.mem_union,
        Set.mem_ofPred_eq]
      constructor
      · intro h i hi
        by_cases hm : memMask s.2.1 X i = true
        · right
          rw [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2]
          exact h (s.1[i]'hi).toTrace ⟨i, hi, hm, rfl⟩
        · left; exact Bool.eq_false_iff.mpr hm
      · rintro h t ⟨i, hi, hm, rfl⟩
        rcases h i hi with hf | hsat
        · rw [hf] at hm; cases hm
        · rwa [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2] at hsat
    | existsTrace π X φ ih =>
      have hbody : BoundedSO 0 true φ := hφ
      have hsub := ih hbody
      have hM : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C1 : Set (FinModelState × ℕ) := { p | memMask p.1.2.1 X p.2 = true }
      let C2 : Set (FinModelState × ℕ) :=
        { p | (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2) ∈ finModelSat φ }
      have hC1 : C1 ∈ SigmaP 1 (encPair encFinModelState encUnary) :=
        mem_SigmaP_of_mem_P ⟨fun p ↦ memMask p.1.2.1 X p.2,
          computableInPolyTime_memMask X, fun _ ↦ Iff.rfl⟩
      have hC2 : C2 ∈ SigmaP 1 (encPair encFinModelState encUnary) := by
        have hred : PolyTimeReducible (encPair encFinModelState encUnary) encFinModelState
            C2 (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encUnary
          have hI := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encFinModelState encUnary)
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod (hSets.prod
            (ComputableInPolyTime.cons' ((ComputableInPolyTime.const π).prod hI) hA))
        exact hred.mem_SigmaP hsub
      have hex := exists_lt_mem_SigmaP hM (inter_mem_SigmaP hC1 hC2)
      convert hex using 1
      ext s
      simp only [finModelSat, Formula.satisfies_existsTrace, setEnvOfFin, C1, C2, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨i, hi, hm, rfl⟩, hsat⟩
        refine ⟨i, hi, hm, ?_⟩
        rwa [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2]
      · rintro ⟨i, hi, hm, hsat⟩
        rw [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2] at hsat
        exact ⟨(s.1[i]'hi).toTrace, ⟨i, hi, hm, rfl⟩, hsat⟩
    | existsSet X φ ih =>
      have hsub := ih (boundedSO_existsSet_body hφ)
      have hN : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C : Set (FinModelState × List Bool) :=
        { p | (p.1.1, (X, p.2) :: p.1.2.1, p.1.2.2) ∈ finModelSat φ }
      have hC : C ∈ SigmaP 1 (encPair encFinModelState encBits) := by
        have hred : PolyTimeReducible (encPair encFinModelState encBits) encFinModelState
            C (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, (X, p.2) :: p.1.2.1, p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encBits
          have hW := ComputableInPolyTime.snd encFinModelState encBits
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod ((ComputableInPolyTime.cons'
            ((ComputableInPolyTime.const X).prod hW) hSets).prod hA)
        exact hred.mem_SigmaP hsub
      have hex := mem_SigmaP_of_exists_length (by omega : 1 ≤ 1) hN hC
      convert hex using 1
      ext s
      simp only [finModelSat, Formula.satisfies_existsSet, C, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, hA, hsat⟩
        obtain ⟨mask, hmlen, rfl⟩ := exists_mask_of_subset s.1 hA
        refine ⟨mask, hmlen, ?_⟩
        rwa [setEnvOfFin_cons]
      · rintro ⟨mask, _, hsat⟩
        rw [setEnvOfFin_cons] at hsat
        exact ⟨finSetOfMask s.1 mask, finSetOfMask_subset s.1 mask, hsat⟩
    | forallSet X φ _ =>
      exfalso
      rcases hφ with h | ⟨h, _⟩ | ⟨_, hlt⟩
      · simp [Formula.outermostSO_eq, Formula.soQuantifiers_forallSet] at h
      · simp [Formula.outermostSO_eq, Formula.soQuantifiers_forallSet] at h
      · omega
  | succ k ihK =>
    intro φ hφ
    induction φ with
    | qf ψ =>
      exact SigmaP_mono (by omega) (ihK (.qf ψ) (Or.inl rfl))
    | forallTrace π X φ ih =>
      have hsub := ih hφ
      have hM : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C1 : Set (FinModelState × ℕ) := { p | memMask p.1.2.1 X p.2 = false }
      let C2 : Set (FinModelState × ℕ) :=
        { p | (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2) ∈ finModelSat φ }
      have hC1 : C1 ∈ SigmaP (k + 2) (encPair encFinModelState encUnary) :=
        mem_SigmaP_of_mem_P ⟨fun p ↦ !memMask p.1.2.1 X p.2,
          ComputableInPolyTime.bool_not.comp (computableInPolyTime_memMask X),
          fun p ↦ by simp [C1]⟩
      have hC2 : C2 ∈ SigmaP (k + 2) (encPair encFinModelState encUnary) := by
        have hred : PolyTimeReducible (encPair encFinModelState encUnary) encFinModelState
            C2 (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encUnary
          have hI := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encFinModelState encUnary)
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod (hSets.prod
            (ComputableInPolyTime.cons' ((ComputableInPolyTime.const π).prod hI) hA))
        exact hred.mem_SigmaP hsub
      have hall := forall_lt_mem_SigmaP hM (union_mem_SigmaP hC1 hC2)
      convert hall using 1
      ext s
      simp only [finModelSat, Formula.satisfies_forallTrace, setEnvOfFin, C1, C2, Set.mem_union,
        Set.mem_ofPred_eq]
      constructor
      · intro h i hi
        by_cases hm : memMask s.2.1 X i = true
        · right
          rw [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2]
          exact h (s.1[i]'hi).toTrace ⟨i, hi, hm, rfl⟩
        · left; exact Bool.eq_false_iff.mpr hm
      · rintro h t ⟨i, hi, hm, rfl⟩
        rcases h i hi with hf | hsat
        · rw [hf] at hm; cases hm
        · rwa [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2] at hsat
    | existsTrace π X φ ih =>
      have hsub := ih hφ
      have hM : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C1 : Set (FinModelState × ℕ) := { p | memMask p.1.2.1 X p.2 = true }
      let C2 : Set (FinModelState × ℕ) :=
        { p | (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2) ∈ finModelSat φ }
      have hC1 : C1 ∈ SigmaP (k + 2) (encPair encFinModelState encUnary) :=
        mem_SigmaP_of_mem_P ⟨fun p ↦ memMask p.1.2.1 X p.2,
          computableInPolyTime_memMask X, fun _ ↦ Iff.rfl⟩
      have hC2 : C2 ∈ SigmaP (k + 2) (encPair encFinModelState encUnary) := by
        have hred : PolyTimeReducible (encPair encFinModelState encUnary) encFinModelState
            C2 (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, p.1.2.1, (π, p.2) :: p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encUnary
          have hI := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encFinModelState encUnary)
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod (hSets.prod
            (ComputableInPolyTime.cons' ((ComputableInPolyTime.const π).prod hI) hA))
        exact hred.mem_SigmaP hsub
      have hex := exists_lt_mem_SigmaP hM (inter_mem_SigmaP hC1 hC2)
      convert hex using 1
      ext s
      simp only [finModelSat, Formula.satisfies_existsTrace, setEnvOfFin, C1, C2, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨i, hi, hm, rfl⟩, hsat⟩
        refine ⟨i, hi, hm, ?_⟩
        rwa [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2]
      · rintro ⟨i, hi, hm, hsat⟩
        rw [envOfFin_finTracesEnv_cons s.1 π i hi s.2.2] at hsat
        exact ⟨(s.1[i]'hi).toTrace, ⟨i, hi, hm, rfl⟩, hsat⟩
    | existsSet X φ ih =>
      have hsub := ih (boundedSO_existsSet_body hφ)
      have hN : ComputableInPolyTime (fun s : FinModelState ↦ s.1.length)
          encFinModelState encUnary :=
        (ComputableInPolyTime.length_list encFinTrace).comp (ComputableInPolyTime.fst _ _)
      let C : Set (FinModelState × List Bool) :=
        { p | (p.1.1, (X, p.2) :: p.1.2.1, p.1.2.2) ∈ finModelSat φ }
      have hC : C ∈ SigmaP (k + 2) (encPair encFinModelState encBits) := by
        have hred : PolyTimeReducible (encPair encFinModelState encBits) encFinModelState
            C (finModelSat φ) := by
          refine ⟨fun p ↦ (p.1.1, (X, p.2) :: p.1.2.1, p.1.2.2), ?_, fun _ ↦ Iff.rfl⟩
          have hS := ComputableInPolyTime.fst encFinModelState encBits
          have hW := ComputableInPolyTime.snd encFinModelState encBits
          have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hS
          have hSA := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hS
          have hSets := (ComputableInPolyTime.fst _ _).comp hSA
          have hA := (ComputableInPolyTime.snd _ _).comp hSA
          exact hT.prod ((ComputableInPolyTime.cons'
            ((ComputableInPolyTime.const X).prod hW) hSets).prod hA)
        exact hred.mem_SigmaP hsub
      have hex := mem_SigmaP_of_exists_length (by omega : 1 ≤ k + 2) hN hC
      convert hex using 1
      ext s
      simp only [finModelSat, Formula.satisfies_existsSet, C, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, hA, hsat⟩
        obtain ⟨mask, hmlen, rfl⟩ := exists_mask_of_subset s.1 hA
        refine ⟨mask, hmlen, ?_⟩
        rwa [setEnvOfFin_cons]
      · rintro ⟨mask, _, hsat⟩
        rw [setEnvOfFin_cons] at hsat
        exact ⟨finSetOfMask s.1 mask, finSetOfMask_subset s.1 mask, hsat⟩
    | forallSet X φ _ =>
      have hlt : (Formula.forallSet X φ).soAlternations < k + 1 := by
        rcases hφ with h | ⟨h, _⟩ | ⟨_, hlt⟩
        · simp [Formula.outermostSO_eq, Formula.soQuantifiers_forallSet] at h
        · simp [Formula.outermostSO_eq, Formula.soQuantifiers_forallSet] at h
        · exact hlt
      have hdual_bnd : BoundedSO k true (Formula.forallSet X φ).dual := by
        rw [boundedSO_dual_iff]
        right; left
        exact ⟨rfl, Nat.lt_succ_iff.mp hlt⟩
      have hdual_mem := ihK (Formula.forallSet X φ).dual hdual_bnd
      have hpi : finModelSat (.forallSet X φ) ∈ PiP (k + 1) encFinModelState := by
        convert compl_mem_PiP_of_mem_SigmaP hdual_mem using 1
        ext s
        simp only [finModelSat, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Formula.satisfies_dual_iff, not_not]
      exact PiP_subset_SigmaP_succ (k + 1) hpi

/-- **Lemma `proofs:hierarchycomplete:lowerboundgen` (`Σ_k` case, `main.tex:603-653`)**:
deciding `Π, Δ ⊨_T φ` for a `Σ_k`-Hyper²LTL formula `φ` given a finite list of stuttering traces
`T` is in `Σ^p_{k+1}`. -/
theorem finModelSat_sigmaK_mem_SigmaP (k : ℕ) (φ : Formula) (hφ : φ.IsSigmaK k) :
    finModelSat φ ∈ SigmaP (k + 1) encFinModelState :=
  finModelSat_boundedSO_mem_SigmaP k φ (Or.inr (Or.inl ⟨hφ.1, hφ.2.le⟩))

/-- **Lemma `proofs:hierarchycomplete:lowerboundgen` (`Π_k` case, `main.tex:603-653`)**:
deciding `Π, Δ ⊨_T φ` for a `Π_k`-Hyper²LTL formula `φ` given a finite list of stuttering traces
`T` is in `Π^p_{k+1}`. -/
theorem finModelSat_piK_mem_PiP (k : ℕ) (φ : Formula) (hφ : φ.IsPiK k) :
    finModelSat φ ∈ PiP (k + 1) encFinModelState := by
  have hdual := finModelSat_sigmaK_mem_SigmaP k φ.dual ((Formula.isSigmaK_dual_iff k φ).mpr hφ)
  convert compl_mem_PiP_of_mem_SigmaP hdual using 1
  ext s
  simp only [finModelSat, Set.mem_compl_iff, Set.mem_ofPred_eq, Formula.satisfies_dual_iff, not_not]

/-- Every Hyper²LTL formula (including purely first-order formulas) lies in
`Σ^p_{φ.soAlternations + 2}` on finite trace lists. -/
theorem finModelSat_mem_SigmaP (φ : Formula) :
    finModelSat φ ∈ SigmaP (φ.soAlternations + 2) encFinModelState := by
  apply finModelSat_boundedSO_mem_SigmaP (φ.soAlternations + 1) φ
  cases h : φ.outermostSO with
  | none => exact Or.inl h
  | some b =>
    cases b
    · exact Or.inr (Or.inr ⟨h, Nat.lt_succ_self _⟩)
    · exact Or.inr (Or.inl ⟨h, Nat.le_succ _⟩)

/-! ### Corollaries `proofs:hierarchycomplete:lowerbound` and `proofs:hierarchycomplete:pspace` -/

/-- Exact duality on tree-shaped Kripke structures (Observation `proofs:hatvarphi`). -/
theorem mcHyper2Tree_dual_iff (φ : Formula) {K : KripkeStructure} (hT : K.IsTreeShaped) :
    K ∈ MCHyper2Tree φ.dual ↔ K ∉ MCHyper2Tree φ := by
  simp only [mem_mcHyper2Tree_iff, Formula.models_iff, Formula.satisfies_dual_iff, hT,
    true_and]

/-- Exact duality on acyclic Kripke structures (Observation `proofs:hatvarphi`). -/
theorem mcHyper2Acyclic_dual_iff (φ : Formula) {K : KripkeStructure} (hA : K.IsAcyclic) :
    K ∈ MCHyper2Acyclic φ.dual ↔ K ∉ MCHyper2Acyclic φ := by
  simp only [mem_mcHyper2Acyclic_iff, Formula.models_iff, Formula.satisfies_dual_iff, hA,
    true_and]

/-- **Corollary `proofs:hierarchycomplete:lowerbound` (`Σ_k` case, `main.tex:659-664`)**:
`MCHyper2Tree φ ∈ Σ^p_{k+1}` whenever `φ` is a `Σ_k`-Hyper²LTL formula. -/
theorem mcHyper2Tree_sigmaK_mem_SigmaP (k : ℕ) (φ : Formula) (hφ : φ.IsSigmaK k) :
    MCHyper2Tree φ ∈ SigmaP (k + 1) encKripke := by
  have hTree : { K : KripkeStructure | K.IsTreeShaped } ∈ SigmaP (k + 1) encKripke :=
    mem_SigmaP_of_mem_P ⟨isTreeShapedBool, computableInPolyTime_isTreeShapedBool,
      fun K ↦ (isTreeShapedBool_eq_true_iff K).symm⟩
  let B : Set KripkeStructure := { K | (extractTreeTraces K, [], []) ∈ finModelSat φ }
  have hB : B ∈ SigmaP (k + 1) encKripke := by
    have hred : PolyTimeReducible encKripke encFinModelState B (finModelSat φ) :=
      ⟨fun K ↦ (extractTreeTraces K, [], []),
        computableInPolyTime_extractTreeTraces.prod
          ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const [])),
        fun _ ↦ Iff.rfl⟩
    exact hred.mem_SigmaP (finModelSat_sigmaK_mem_SigmaP k φ hφ)
  convert inter_mem_SigmaP hTree hB using 1
  ext K
  simp only [mem_mcHyper2Tree_iff, B, finModelSat, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Formula.models_iff, and_congr_right_iff]
  intro hT
  have htr : finTraceSet (extractTreeTraces K) = K.traces := (tree_traces_eq_extract hT).symm
  have henv : envOfFin (finTracesEnv (extractTreeTraces K) []) = Formula.emptyTraceEnv := by
    funext π n; simp [finTracesEnv_nil, envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
  rw [htr, setEnvOfFin_nil, htr, henv]

/-- **Corollary `proofs:hierarchycomplete:lowerbound` (`Π_k` case, `main.tex:659-664`)**:
`MCHyper2Tree φ ∈ Π^p_{k+1}` whenever `φ` is a `Π_k`-Hyper²LTL formula. -/
theorem mcHyper2Tree_piK_mem_PiP (k : ℕ) (φ : Formula) (hφ : φ.IsPiK k) :
    MCHyper2Tree φ ∈ PiP (k + 1) encKripke := by
  have hTree : { K : KripkeStructure | K.IsTreeShaped } ∈ PiP (k + 1) encKripke :=
    mem_PiP_of_mem_P ⟨isTreeShapedBool, computableInPolyTime_isTreeShapedBool,
      fun K ↦ (isTreeShapedBool_eq_true_iff K).symm⟩
  have hDual := mcHyper2Tree_sigmaK_mem_SigmaP k φ.dual ((Formula.isSigmaK_dual_iff k φ).mpr hφ)
  convert inter_mem_PiP hTree (compl_mem_PiP_of_mem_SigmaP hDual) using 1
  ext K
  simp only [mem_mcHyper2Tree_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
    Formula.models_iff, Formula.satisfies_dual_iff]
  tauto

/-- **Corollary `proofs:hierarchycomplete:pspace` (`main.tex:666-668`)**: for every Hyper²LTL
formula `φ`, `MCHyper2Tree φ ∈ PSPACE` (data complexity). -/
theorem mcHyper2Tree_mem_PSPACE (φ : Formula) :
    MCHyper2Tree φ ∈ PSPACE encKripke := by
  have hTree : { K : KripkeStructure | K.IsTreeShaped } ∈
      SigmaP (φ.soAlternations + 2) encKripke :=
    mem_SigmaP_of_mem_P ⟨isTreeShapedBool, computableInPolyTime_isTreeShapedBool,
      fun K ↦ (isTreeShapedBool_eq_true_iff K).symm⟩
  let B : Set KripkeStructure := { K | (extractTreeTraces K, [], []) ∈ finModelSat φ }
  have hB : B ∈ SigmaP (φ.soAlternations + 2) encKripke := by
    have hred : PolyTimeReducible encKripke encFinModelState B (finModelSat φ) :=
      ⟨fun K ↦ (extractTreeTraces K, [], []),
        computableInPolyTime_extractTreeTraces.prod
          ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const [])),
        fun _ ↦ Iff.rfl⟩
    exact hred.mem_SigmaP (finModelSat_mem_SigmaP φ)
  have hMem : MCHyper2Tree φ ∈ SigmaP (φ.soAlternations + 2) encKripke := by
    convert inter_mem_SigmaP hTree hB using 1
    ext K
    simp only [mem_mcHyper2Tree_iff, B, finModelSat, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Formula.models_iff, and_congr_right_iff]
    intro hT
    have htr : finTraceSet (extractTreeTraces K) = K.traces := (tree_traces_eq_extract hT).symm
    have henv : envOfFin (finTracesEnv (extractTreeTraces K) []) = Formula.emptyTraceEnv := by
      funext π n
      simp [finTracesEnv_nil, envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
    rw [htr, setEnvOfFin_nil, htr, henv]
  exact SigmaP_subset_PSPACE (φ.soAlternations + 2) hMem

end Papers.arxiv_2601_12361
