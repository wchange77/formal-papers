module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Notation

/-!
# Defunctionalized CPS List Reverse and Length

Formalizes Section 3 (`main.tex:163-259`) and Appendices B–D (`main.tex:569-640`) of
`arXiv:2011.14044`:

1. Higher-order CPS list reversal (`reverseAuxCps`, `reverseCps`), its defunctionalized first-order
   counterpart (`RevKont`, `applyRev`, `reverseAuxDefun`, `reverseDefun`), exact equivalence with
   `List.reverse`, the concrete stack trace on `[1, 2, 3]` from Appendix C (`main.tex:586-613`),
   and the invariance of the accumulator argument noted at `main.tex:613`.
2. Higher-order CPS list length (`lengthCps`, `lenCps`), its defunctionalized counterpart
   (`LenKont`, `postLen`, `applyLen`, `lengthDefun`, `lengthFin`), and all Why3 verification
   conditions from Section 3.2 and Appendix D (`main.tex:216-254, 623-639`).

## Main definitions

* `Papers.arxiv_2011_14044.RevKont`, `applyRev`, `reverseAuxDefun`, `reverseDefun`:
  Defunctionalized CPS list reversal.
* `Papers.arxiv_2011_14044.LenKont`, `postLen`, `applyLen`, `lengthDefun`, `lengthFin`:
  Defunctionalized CPS list length and its `post` specification predicate.

## Main results

* `Papers.arxiv_2011_14044.reverseDefun_eq_cps` and `reverseDefun_eq_reverse`: Equivalence
  between defunctionalized reverse, CPS reverse, and `List.reverse`.
* `Papers.arxiv_2011_14044.postLen_applyLen`, `postLen_lengthDefun`, and
  `lengthFin_eq_length`: Why3 verification conditions for defunctionalized `length`.
-/

public section

namespace Papers.arxiv_2011_14044

universe u v

/-! ### Section 3.1 & Appendices B–C: CPS and Defunctionalized List Reversal -/

/-- Higher-order CPS auxiliary reversal function (`main.tex:169-171`). -/
def reverseAuxCps {α : Type u} : List α → (List α → List α) → List α
  | [], k => k []
  | x :: t, k => reverseAuxCps t (fun r ↦ x :: k r)

/-- Higher-order CPS list reversal (`main.tex:173`). -/
def reverseCps {α : Type u} (l : List α) : List α :=
  reverseAuxCps l (fun r ↦ r)

/-- Equation lemma for `reverseAuxCps` on the empty list. -/
@[simp]
theorem reverseAuxCps_nil {α : Type u} (k : List α → List α) :
    reverseAuxCps [] k = k [] := by
  simp [reverseAuxCps]

/-- Equation lemma for `reverseAuxCps` on a cons cell. -/
@[simp]
theorem reverseAuxCps_cons {α : Type u} (x : α) (t : List α) (k : List α → List α) :
    reverseAuxCps (x :: t) k = reverseAuxCps t (fun r ↦ x :: k r) := by
  simp [reverseAuxCps]

/-- Defunctionalized continuation type for list reversal (`main.tex:177, 571`):
`kid` represents `fun r ↦ r` and `krev x k` represents `fun r ↦ x :: k r`. -/
inductive RevKont (α : Type u) : Type u where
  /-- Identity continuation `fun r ↦ r`. -/
  | kid : RevKont α
  /-- Cons continuation `fun r ↦ x :: k r`. -/
  | krev (x : α) (k : RevKont α) : RevKont α
  deriving DecidableEq, Repr

instance instInhabitedRevKont {α : Type u} : Inhabited (RevKont α) := ⟨.kid⟩

/-- Defunctionalized application for `RevKont` (`main.tex:182-184, 573-575`). -/
def applyRev {α : Type u} : RevKont α → List α → List α
  | .kid, arg => arg
  | .krev x k, arg => x :: applyRev k arg

/-- Equation lemma for `applyRev` on `RevKont.kid`. -/
@[simp]
theorem applyRev_kid {α : Type u} (arg : List α) :
    applyRev .kid arg = arg := by
  simp [applyRev]

/-- Equation lemma for `applyRev` on `RevKont.krev`. -/
@[simp]
theorem applyRev_krev {α : Type u} (x : α) (k : RevKont α) (arg : List α) :
    applyRev (.krev x k) arg = x :: applyRev k arg := by
  simp [applyRev]

/-- Defunctionalized auxiliary list reversal (`main.tex:191-193, 577-579`). -/
def reverseAuxDefun {α : Type u} : List α → RevKont α → List α
  | [], k => applyRev k []
  | x :: t, k => reverseAuxDefun t (.krev x k)

/-- Equation lemma for `reverseAuxDefun` on the empty list. -/
@[simp]
theorem reverseAuxDefun_nil {α : Type u} (k : RevKont α) :
    reverseAuxDefun [] k = applyRev k [] := by
  simp [reverseAuxDefun]

/-- Equation lemma for `reverseAuxDefun` on a cons cell. -/
@[simp]
theorem reverseAuxDefun_cons {α : Type u} (x : α) (t : List α) (k : RevKont α) :
    reverseAuxDefun (x :: t) k = reverseAuxDefun t (.krev x k) := by
  simp [reverseAuxDefun]

/-- Defunctionalized top-level list reversal (`main.tex:195, 581`). -/
def reverseDefun {α : Type u} (l : List α) : List α :=
  reverseAuxDefun l .kid

/-- Observation from Appendix C (`main.tex:613`): `applyRev k arg` threads `arg` unchanged to the
bottom of the continuation, so `applyRev k arg = applyRev k [] ++ arg`. -/
theorem applyRev_eq_append {α : Type u} (k : RevKont α) (arg : List α) :
    applyRev k arg = applyRev k [] ++ arg := by
  induction k with
  | kid => simp
  | krev x k ih => simp [ih]

/-- Exact simulation between defunctionalized and higher-order CPS reversal. -/
theorem reverseAuxDefun_eq_cps {α : Type u} (l : List α) (k : RevKont α) :
    reverseAuxDefun l k = reverseAuxCps l (applyRev k) := by
  induction l generalizing k with
  | nil => simp
  | cons x t ih =>
    simpa [applyRev] using ih (.krev x k)

/-- Top-level equivalence between defunctionalized and CPS list reversal (`main.tex:169-196`). -/
theorem reverseDefun_eq_cps {α : Type u} (l : List α) :
    reverseDefun l = reverseCps l := by
  simpa [reverseDefun, reverseCps, applyRev] using reverseAuxDefun_eq_cps l .kid

/-- Characterization of `reverseAuxDefun` in terms of `List.reverse` and `applyRev`. -/
theorem reverseAuxDefun_eq_reverse_append {α : Type u} (l : List α) (k : RevKont α) :
    reverseAuxDefun l k = l.reverse ++ applyRev k [] := by
  induction l generalizing k with
  | nil => simp
  | cons x t ih =>
    simp [ih, List.reverse_cons, List.append_assoc]

/-- Functional correctness of defunctionalized reversal (`main.tex:167-196`):
`reverseDefun l = l.reverse`. -/
theorem reverseDefun_eq_reverse {α : Type u} (l : List α) :
    reverseDefun l = l.reverse := by
  simp [reverseDefun, reverseAuxDefun_eq_reverse_append]

/-- Functional correctness of higher-order CPS reversal (`main.tex:169-173`):
`reverseCps l = l.reverse`. -/
theorem reverseCps_eq_reverse {α : Type u} (l : List α) :
    reverseCps l = l.reverse := by
  rw [← reverseDefun_eq_cps, reverseDefun_eq_reverse]

/-- Exact verification of every evaluation step in the Appendix C stack trace
(`main.tex:588-610`) on `[1, 2, 3]`. -/
theorem reverseDefun_stack_trace :
    reverseDefun ([1, 2, 3] : List ℤ) = reverseAuxDefun [1, 2, 3] .kid ∧
    reverseAuxDefun ([1, 2, 3] : List ℤ) .kid = reverseAuxDefun [2, 3] (.krev 1 .kid) ∧
    reverseAuxDefun ([2, 3] : List ℤ) (.krev 1 .kid) =
      reverseAuxDefun [3] (.krev 2 (.krev 1 .kid)) ∧
    reverseAuxDefun ([3] : List ℤ) (.krev 2 (.krev 1 .kid)) =
      reverseAuxDefun [] (.krev 3 (.krev 2 (.krev 1 .kid))) ∧
    reverseAuxDefun ([] : List ℤ) (.krev 3 (.krev 2 (.krev 1 .kid))) =
      applyRev (.krev 3 (.krev 2 (.krev 1 .kid))) [] ∧
    applyRev (.krev (3 : ℤ) (.krev 2 (.krev 1 .kid))) [] = [3, 2, 1] := by
  refine ⟨by simp [reverseDefun], by simp, by simp, by simp, by simp, by simp⟩

/-! ### Section 3.2 & Appendix D: Proving Defunctionalized CPS List Length -/

/-- Higher-order CPS auxiliary list length (`main.tex:205-209`). -/
def lengthCps {α : Type u} {β : Type v} : List α → (ℤ → β) → β
  | [], k => k 0
  | _ :: t, k => lengthCps t (fun n ↦ k (1 + n))

/-- Higher-order CPS list length (`main.tex:211-212`). -/
def lenCps {α : Type u} (l : List α) : ℤ :=
  lengthCps l (fun x ↦ x)

/-- Equation lemma for `lengthCps` on the empty list. -/
@[simp]
theorem lengthCps_nil {α : Type u} {β : Type v} (k : ℤ → β) :
    lengthCps ([] : List α) k = k 0 := by
  simp [lengthCps]

/-- Equation lemma for `lengthCps` on a cons cell. -/
@[simp]
theorem lengthCps_cons {α : Type u} {β : Type v} (x : α) (t : List α) (k : ℤ → β) :
    lengthCps (x :: t) k = lengthCps t (fun n ↦ k (1 + n)) := by
  simp [lengthCps]

/-- Defunctionalized continuation type for list length (`main.tex:242`). -/
inductive LenKont : Type where
  /-- Identity continuation `fun x ↦ x`. -/
  | kid : LenKont
  /-- Increment continuation `fun n ↦ k (1 + n)`. -/
  | klen (k : LenKont) : LenKont
  deriving DecidableEq, Repr

instance instInhabitedLenKont : Inhabited LenKont := ⟨.kid⟩

/-- Defunctionalized postcondition predicate for `LenKont` (`main.tex:248-252`). -/
def postLen : LenKont → ℤ → ℤ → Prop
  | .kid, n, res => res = n
  | .klen k, n, res => postLen k (n + 1) res

/-- Equation lemma for `postLen` on `LenKont.kid`. -/
@[simp]
theorem postLen_kid (n res : ℤ) : postLen .kid n res ↔ res = n := by
  simp [postLen]

/-- Equation lemma for `postLen` on `LenKont.klen`. -/
@[simp]
theorem postLen_klen (k : LenKont) (n res : ℤ) :
    postLen (.klen k) n res ↔ postLen k (n + 1) res := by
  simp [postLen]

/-- Defunctionalized application for `LenKont` (`main.tex:623-628`). -/
def applyLen : LenKont → ℤ → ℤ
  | .kid, arg => arg
  | .klen k, arg => applyLen k (1 + arg)

/-- Equation lemma for `applyLen` on `LenKont.kid`. -/
@[simp]
theorem applyLen_kid (arg : ℤ) : applyLen .kid arg = arg := by
  simp [applyLen]

/-- Equation lemma for `applyLen` on `LenKont.klen`. -/
@[simp]
theorem applyLen_klen (k : LenKont) (arg : ℤ) :
    applyLen (.klen k) arg = applyLen k (1 + arg) := by
  simp [applyLen]

/-- Defunctionalized auxiliary list length (`main.tex:630-635`). -/
def lengthDefun {α : Type u} : List α → LenKont → ℤ
  | [], k => applyLen k 0
  | _ :: t, k => lengthDefun t (.klen k)

/-- Equation lemma for `lengthDefun` on the empty list. -/
@[simp]
theorem lengthDefun_nil {α : Type u} (k : LenKont) :
    lengthDefun ([] : List α) k = applyLen k 0 := by
  simp [lengthDefun]

/-- Equation lemma for `lengthDefun` on a cons cell. -/
@[simp]
theorem lengthDefun_cons {α : Type u} (x : α) (t : List α) (k : LenKont) :
    lengthDefun (x :: t) k = lengthDefun t (.klen k) := by
  simp [lengthDefun]

/-- Defunctionalized top-level list length (`main.tex:637-639`). -/
def lengthFin {α : Type u} (l : List α) : ℤ :=
  lengthDefun l .kid

/-- Exact characterization of `postLen`: `postLen k n res ↔ res = applyLen k n`. -/
theorem postLen_iff (k : LenKont) (n res : ℤ) :
    postLen k n res ↔ res = applyLen k n := by
  induction k generalizing n with
  | kid => simp
  | klen k ih =>
    simpa [Int.add_comm] using ih (n + 1)

/-- Why3 verification condition for `applyLen` (`main.tex:624`):
`ensures { post k arg result }`. -/
theorem postLen_applyLen (k : LenKont) (arg : ℤ) :
    postLen k arg (applyLen k arg) :=
  (postLen_iff k arg (applyLen k arg)).mpr rfl

/-- Why3 verification condition for `lengthDefun` (`main.tex:231, 631`):
`ensures { post k (length l) result }`. -/
theorem postLen_lengthDefun {α : Type u} (l : List α) (k : LenKont) :
    postLen k (l.length : ℤ) (lengthDefun l k) := by
  induction l generalizing k with
  | nil =>
    simpa using postLen_applyLen k 0
  | cons _ t ih =>
    have h := ih (.klen k)
    simpa [postLen_klen, Int.natCast_succ, Int.add_comm] using h

/-- Why3 verification condition for `lengthFin` (`main.tex:217, 638`):
`ensures { result = length l }`. -/
theorem lengthFin_eq_length {α : Type u} (l : List α) :
    lengthFin l = (l.length : ℤ) := by
  simpa [lengthFin] using postLen_lengthDefun l .kid

/-- Exact simulation between `lengthDefun` and higher-order `lengthCps`. -/
theorem lengthDefun_eq_cps {α : Type u} (l : List α) (k : LenKont) :
    lengthDefun l k = lengthCps l (applyLen k) := by
  induction l generalizing k with
  | nil => simp
  | cons _ t ih =>
    simpa [applyLen] using ih (.klen k)

/-- Top-level equivalence between defunctionalized `lengthFin` and higher-order `lenCps`. -/
theorem lengthFin_eq_lenCps {α : Type u} (l : List α) :
    lengthFin l = lenCps l := by
  simpa [lengthFin, lenCps, applyLen] using lengthDefun_eq_cps l .kid

/-- Higher-order specification soundness for `lengthCps` (`main.tex:228-238`): for any
continuation `k` and relational postcondition `post` satisfied by `k`, `lengthCps l k` satisfies
`post (length l) result`. -/
theorem lengthCps_spec {α : Type u} {β : Type v} (l : List α) (k : ℤ → β)
    (post : ℤ → β → Prop) (hk : ∀ n, post n (k n)) :
    post (l.length : ℤ) (lengthCps l k) := by
  induction l generalizing k post with
  | nil =>
    simpa using hk 0
  | cons _ t ih =>
    have h := ih (fun n ↦ k (1 + n)) (fun n r ↦ post (1 + n) r) (fun n ↦ hk (1 + n))
    simpa [Int.natCast_succ, Int.add_comm] using h

/-- Functional correctness of higher-order CPS `lenCps` (`main.tex:217`). -/
theorem lenCps_eq_length {α : Type u} (l : List α) :
    lenCps l = (l.length : ℤ) := by
  rw [← lengthFin_eq_lenCps, lengthFin_eq_length]

/-- Non-degenerate ground witness exercising both defunctionalized list reversal and list length. -/
theorem listExamples_nonvacuity :
    reverseDefun ([10, 20, 30] : List ℤ) = [30, 20, 10] ∧
    lengthFin ([10, 20, 30] : List ℤ) = 3 ∧
    postLen (.klen (.klen .kid)) 3 5 := by
  refine ⟨by simp [reverseDefun], by simp [lengthFin], by simp⟩

end Papers.arxiv_2011_14044
