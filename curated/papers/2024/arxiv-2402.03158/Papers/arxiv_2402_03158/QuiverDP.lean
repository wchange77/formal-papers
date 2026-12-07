module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael
   Mitzenmacher, Shay Vargaftik, "Optimal and Near-Optimal Adaptive Vector Quantization",
   arXiv:2402.03158 (v1), https://arxiv.org/abs/2402.03158v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03158.PrefixDP
public import PaperLib.Optimization.Combinatorial.Smawk

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The QUIVER Algorithm via Quadrangle Inequality and SMAWK

This module formalizes the quadrangle inequality for the interval quantization variance cost
`C[k, j]`, the resulting total monotonicity of the DP transition matrix `A[k, j] = DP[i - 1, k]
+ C[k, j]`, a bounded-domain SMAWK DP step lemma via clamped costs `wClamp` and matrix
congruence `smawk_congr`, and the `O(s * d)` QUIVER algorithm (`quiverDP`, `quiverK`,
`quiverTrace`, `quiverQueries`) from `neurips_2024.tex`
(`arXiv:2402.03158v1`), under standard Lean axioms.

## Main declarations

* `quad1`, `quad2`, `quad3`, `intervalCost_quadrangle`, `intervalCost_fin_isQuadrangle`:
  pointwise quadrangle inequalities (`eq:quad1`–`eq:quad3`), the quadrangle inequality on
  `intervalCost`, and its `Fin d` instance.
* `wClamp`, `wClamp_isQuadrangle`, `scanRowMin_congr`, `smawkReduceAux_congr`,
  `smawkReduce_congr`, `smawkInterpolate_congr`, `smawk_congr`, `smawkRowMinima_congr`,
  `smawkQueries_congr`:
  cost clamping on `[kMin, n]` and congruence of SMAWK on `rows × cols`.
* `bounded_quadrangle_smawkRowMinima_length`, `bounded_quadrangle_dp_step_eq_smawk`,
  `dpMatrix_intervalCost_isTotallyMonotoneMin`,
  `dpMatrix_wClamp_intervalCost_isTotallyMonotoneMin`:
  bounded-quadrangle SMAWK DP step correctness/query bound and total monotonicity of `dpMatrix`.
* `quiverRowMinima`, `quiverK`, `quiverDP`, `quiverTrace`, `quiverQueries`, `quiverK_spec`,
  `quiverDP_eq_dpMSE`, `quiverDP_eq_optMSE`, `quiverTrace_card_le`, `quiverTrace_correct`,
  `quiverQueries_le`:
  the QUIVER algorithm, optimality equivalence `quiverDP X s (d - 1) = optMSE X s`, traceback
  correctness, and the `24 * d * (s - 2)` query-complexity bound.

## Source correspondence

Corresponds to `neurips_2024.tex` (`arXiv:2402.03158v1`),
Section 4 (`\label{sec:concave}`: Lemma 4.2 `\label{lem:Cisquanrangle}`, `\eqref{eq:quad1}`–
`\eqref{eq:quad3}`, total monotonicity of `A`, and Algorithm 1 `\label{alg:concdp}`, QUIVER)
and Appendix B. The uncompiled `\ifalse ... \fi` draft at lines 471–575 is
excluded.

## Formalization Notes

None (uses half-open `Finset.Ioc` via `intervalCost_eq_Ioc` to avoid boundary double-counting
in the proof of `\label{lem:Cisquanrangle}`).
-/

public section

namespace Papers.arxiv_2402_03158

section QuadrangleInequality

/-- Pointwise inequality `(x_c - x)(x - x_a) ≤ (x_d - x)(x - x_a)` for `x_a ≤ x` and
`x_c ≤ x_d` (`eq:quad1`). -/
theorem quad1 {xa xc xd x : ℝ} (hax : xa ≤ x) (hcd : xc ≤ xd) :
    (xc - x) * (x - xa) ≤ (xd - x) * (x - xa) :=
  mul_le_mul_of_nonneg_right (sub_le_sub_right hcd x) (sub_nonneg.mpr hax)

/-- Pointwise inequality `(x_d - x)(x - x_b) ≤ (x_d - x)(x - x_a)` for `x_a ≤ x_b` and
`x ≤ x_d` (`eq:quad2`). -/
theorem quad2 {xa xb xd x : ℝ} (hab : xa ≤ xb) (hxd : x ≤ xd) :
    (xd - x) * (x - xb) ≤ (xd - x) * (x - xa) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left hab x) (sub_nonneg.mpr hxd)

/-- Pointwise middle-interval inequality (`eq:quad3`):
`(x_c - x)(x - x_a) + (x_d - x)(x - x_b) ≤ (x_c - x)(x - x_b) + (x_d - x)(x - x_a)`
for `x_a ≤ x_b` and `x_c ≤ x_d`. -/
theorem quad3 {xa xb xc xd : ℝ} (x : ℝ) (hab : xa ≤ xb) (hcd : xc ≤ xd) :
    (xc - x) * (x - xa) + (xd - x) * (x - xb) ≤
      (xc - x) * (x - xb) + (xd - x) * (x - xa) := by
  have hid : (xc - x) * (x - xa) + (xd - x) * (x - xb) =
      (xc - x) * (x - xb) + (xd - x) * (x - xa) + (xa - xb) * (xd - xc) := by ring
  have hprod : (xa - xb) * (xd - xc) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (sub_nonneg.mpr hcd)
  linarith

private lemma sum_Ioc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ ℓ ∈ Finset.Ioc a c, f ℓ =
      (∑ ℓ ∈ Finset.Ioc a b, f ℓ) + ∑ ℓ ∈ Finset.Ioc b c, f ℓ := by
  have hU : Finset.Ioc a c = Finset.Ioc a b ∪ Finset.Ioc b c := by
    ext ℓ; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hD : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2; rw [Finset.mem_Ioc] at h1 h2; omega
  rw [hU, Finset.sum_union hD]

/-- **Quadrangle Inequality for `intervalCost`**: for sorted `X` and `a ≤ b ≤ c ≤ e < d`,
`C[a, c] + C[b, e] ≤ C[a, e] + C[b, c]` (`lem:Cisquanrangle`). -/
theorem intervalCost_quadrangle {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) (hed : e < d) :
    intervalCost X a c + intervalCost X b e ≤ intervalCost X a e + intervalCost X b c := by
  have hac : a ≤ c := hab.trans hbc
  have hbe : b ≤ e := hbc.trans hce
  rw [intervalCost_eq_Ioc X hac, intervalCost_eq_Ioc X hbe,
    intervalCost_eq_Ioc X (hac.trans hce), intervalCost_eq_Ioc X hbc,
    sum_Ioc_split _ hab hbc, sum_Ioc_split _ hbc hce,
    sum_Ioc_split _ hac hce, sum_Ioc_split _ hab hbc]
  have hxc_le_xe : xAt X c ≤ xAt X e := xAt_monotone hX hce hed
  have hxa_le_xb : xAt X a ≤ xAt X b := xAt_monotone hX hab (lt_of_le_of_lt hbe hed)
  have h1 : (∑ ℓ ∈ Finset.Ioc a b, (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X a)) ≤
      ∑ ℓ ∈ Finset.Ioc a b, (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ quad1
      (xAt_monotone hX (Finset.mem_Ioc.mp hℓ).1.le
        (lt_of_le_of_lt ((Finset.mem_Ioc.mp hℓ).2.trans hbe) hed)) hxc_le_xe
  have h2 : (∑ ℓ ∈ Finset.Ioc c e, (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X b)) ≤
      ∑ ℓ ∈ Finset.Ioc c e, (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a) :=
    Finset.sum_le_sum fun ℓ hℓ ↦ quad2 hxa_le_xb (xAt_monotone hX (Finset.mem_Ioc.mp hℓ).2 hed)
  have h3 : (∑ ℓ ∈ Finset.Ioc b c, (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X a)) +
        (∑ ℓ ∈ Finset.Ioc b c, (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X b)) ≤
      (∑ ℓ ∈ Finset.Ioc b c, (xAt X e - xAt X ℓ) * (xAt X ℓ - xAt X a)) +
        (∑ ℓ ∈ Finset.Ioc b c, (xAt X c - xAt X ℓ) * (xAt X ℓ - xAt X b)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    exact (quad3 (xAt X ℓ) hxa_le_xb hxc_le_xe).trans_eq (add_comm _ _)
  linarith

/-- On `Fin d`, `intervalCost X` satisfies `Optimization.IsQuadrangle` for sorted `X`. -/
theorem intervalCost_fin_isQuadrangle {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    Optimization.IsQuadrangle (fun a b : Fin d ↦ intervalCost X a.1 b.1) :=
  fun _ _ _ e hab hbc hce ↦ intervalCost_quadrangle hX hab hbc hce e.isLt

end QuadrangleInequality

section BoundedQuadrangleSMAWK

/-- Cost matrix clamped to `[kMin, n]`: `wClamp w kMin n a b = w (min (max a kMin) n)
(min (max b kMin) n)`. -/
def wClamp {α : Type*} (w : ℕ → ℕ → α) (kMin n a b : ℕ) : α :=
  w (min (max a kMin) n) (min (max b kMin) n)

theorem wClamp_def {α : Type*} (w : ℕ → ℕ → α) (kMin n a b : ℕ) :
    wClamp w kMin n a b = w (min (max a kMin) n) (min (max b kMin) n) := by
  rfl

@[simp]
theorem wClamp_eq_self {α : Type*} (w : ℕ → ℕ → α) {kMin n a b : ℕ}
    (ha1 : kMin ≤ a) (ha2 : a ≤ n) (hb1 : kMin ≤ b) (hb2 : b ≤ n) :
    wClamp w kMin n a b = w a b := by
  rw [wClamp_def, max_eq_left ha1, min_eq_left ha2, max_eq_left hb1, min_eq_left hb2]

/-- A cost `w` satisfying the quadrangle inequality on `[kMin, n]` yields a globally
quadrangle-inequality cost `wClamp w kMin n` via monotone pullback to `Set.Icc kMin n`. -/
theorem wClamp_isQuadrangle {α : Type*} [Add α] [LE α] {w : ℕ → ℕ → α} {kMin n : ℕ}
    (hkn : kMin ≤ n) (hw : ∀ ⦃a b c e : ℕ⦄,
      kMin ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ n → w a c + w b e ≤ w a e + w b c) :
    Optimization.IsQuadrangle (wClamp w kMin n) := by
  intro a b c e hab hbc hce
  have hclamp : ∀ ⦃x y : ℕ⦄, x ≤ y → min (max x kMin) n ≤ min (max y kMin) n :=
    fun _ _ h ↦ min_le_min_right n (max_le_max_right kMin h)
  exact hw (le_min (le_max_right a kMin) hkn) (hclamp hab) (hclamp hbc) (hclamp hce)
    (min_le_right _ _)

/-- `Optimization.scanRowMin` depends only on entries of `M` in row `r` on `best :: cs`. -/
theorem scanRowMin_congr {ι κ α : Type*} [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {r : ι} :
    ∀ {cs : List κ} {best : κ} (q : ℕ), (∀ c ∈ best :: cs, M₁ r c = M₂ r c) →
      Optimization.scanRowMin M₁ r cs best q = Optimization.scanRowMin M₂ r cs best q
  | [], _, _, _ => by rw [Optimization.scanRowMin_nil, Optimization.scanRowMin_nil]
  | c :: cs, best, q, hM => by
    change (if M₁ r best ≤ M₁ r c then Optimization.scanRowMin M₁ r cs best (q + 2)
      else Optimization.scanRowMin M₁ r cs c (q + 2)) =
      (if M₂ r best ≤ M₂ r c then Optimization.scanRowMin M₂ r cs best (q + 2)
        else Optimization.scanRowMin M₂ r cs c (q + 2))
    rw [hM best List.mem_cons_self, hM c (List.mem_cons_of_mem _ List.mem_cons_self)]
    split_ifs
    · exact scanRowMin_congr (q + 2) fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hM x List.mem_cons_self
        · exact hM x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    · exact scanRowMin_congr (q + 2) fun x hx ↦ hM x (List.mem_cons_of_mem _ hx)

private lemma smawkReduceAux_nil_cons {ι κ α : Type*} [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (rows : List ι) (c : κ) (cs : List κ) (q : ℕ) :
    Optimization.smawkReduceAux M rows [] (c :: cs) q =
      if 0 < rows.length then Optimization.smawkReduceAux M rows [c] cs q else ([], q) := by
  suffices h : ∀ stack rem : List κ, stack = [] → rem = c :: cs →
      Optimization.smawkReduceAux M rows stack rem q =
        if 0 < rows.length then Optimization.smawkReduceAux M rows [c] cs q else ([], q) from
    h [] (c :: cs) rfl rfl
  intro stack rem h1 h2; fun_induction Optimization.smawkReduceAux M rows stack rem q <;> simp_all

private lemma smawkReduceAux_cons_cons {ι κ α : Type*} [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (rows : List ι) (s : κ) (ss : List κ) (c : κ) (cs : List κ) (q : ℕ) :
    Optimization.smawkReduceAux M rows (s :: ss) (c :: cs) q =
      let k := (s :: ss).length
      if hk : k - 1 < rows.length then
        let r := rows[k - 1]
        if M r s ≤ M r c then
          if k < rows.length then Optimization.smawkReduceAux M rows (c :: s :: ss) cs (q + 2)
          else Optimization.smawkReduceAux M rows (s :: ss) cs (q + 2)
        else Optimization.smawkReduceAux M rows ss (c :: cs) (q + 2)
      else ((s :: ss).reverse, q) := by
  suffices h : ∀ stack rem : List κ, stack = s :: ss → rem = c :: cs →
      Optimization.smawkReduceAux M rows stack rem q =
        let k := (s :: ss).length
        if hk : k - 1 < rows.length then
          let r := rows[k - 1]
          if M r s ≤ M r c then
            if k < rows.length then Optimization.smawkReduceAux M rows (c :: s :: ss) cs (q + 2)
            else Optimization.smawkReduceAux M rows (s :: ss) cs (q + 2)
          else Optimization.smawkReduceAux M rows ss (c :: cs) (q + 2)
        else ((s :: ss).reverse, q) from h (s :: ss) (c :: cs) rfl rfl
  intro stack rem h1 h2
  fun_induction Optimization.smawkReduceAux M rows stack rem q
  · simp at h2
  · simp at h1
  · simp at h1
  all_goals
    rcases List.cons.inj h1 with ⟨rfl, rfl⟩; rcases List.cons.inj h2 with ⟨rfl, rfl⟩
    dsimp only; split_ifs <;> first | rfl | contradiction

private lemma smawkReduce_subset {ι κ α : Type*} [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (rows : List ι) (cols : List κ) :
    (Optimization.smawkReduce M rows cols).1 ⊆ cols := by
  have haux : ∀ (stack rem : List κ) (q : ℕ),
      (Optimization.smawkReduceAux M rows stack rem q).1 ⊆ stack.reverse ++ rem := by
    intro stack rem q; fun_induction Optimization.smawkReduceAux M rows stack rem q
    · simp
    · rename_i ih; intro x hx; simpa using ih hx
    · simp
    · rename_i ih; intro x hx; simpa [List.reverse_cons, List.append_assoc] using ih hx
    · rename_i ih; intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp (ih hx)).imp_right (List.mem_cons_of_mem _))
    · rename_i ih; intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp (ih hx)).imp_left fun h ↦ by
        simp [List.reverse_cons, h])
    · simp
  rw [Optimization.smawkReduce_def]; simpa using haux [] cols 0

/-- `Optimization.smawkReduceAux` depends only on entries of `M` on `rows × (stack ∪ rem)`. -/
theorem smawkReduceAux_congr {ι κ α : Type*} [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {rows : List ι} {stack rem : List κ} {q : ℕ}
    (hM : ∀ r ∈ rows, ∀ c, (c ∈ stack ∨ c ∈ rem) → M₁ r c = M₂ r c) :
    Optimization.smawkReduceAux M₁ rows stack rem q =
      Optimization.smawkReduceAux M₂ rows stack rem q := by
  fun_induction Optimization.smawkReduceAux M₁ rows stack rem q
  · rename_i st q'
    suffices h : ∀ rem', rem' = [] →
        (st.reverse, q') = Optimization.smawkReduceAux M₂ rows st rem' q' from h [] rfl
    intro rem' hrem'; fun_induction Optimization.smawkReduceAux M₂ rows st rem' q' <;> simp_all
  · rename_i c cs q' hlen ih
    rw [smawkReduceAux_nil_cons]; simp only [hlen, ↓reduceIte]
    refine ih fun r hr x hx ↦ hM r hr x ?_
    rcases hx with hx | hx
    · rw [List.mem_singleton] at hx; subst hx; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ hx)
  · rename_i hlen; rw [smawkReduceAux_nil_cons]; simp only [hlen, ↓reduceIte]
  · rename_i s ss c cs q' k hk r hle hklen ih
    rw [smawkReduceAux_cons_cons]; dsimp only
    have hle2 : M₂ rows[(s :: ss).length - 1] s ≤ M₂ rows[(s :: ss).length - 1] c := by
      change M₂ r s ≤ M₂ r c
      rwa [← hM r (List.getElem_mem hk) s (Or.inl List.mem_cons_self),
        ← hM r (List.getElem_mem hk) c (Or.inr List.mem_cons_self)]
    split_ifs <;> try contradiction
    refine ih fun r' hr' x hx ↦ hM r' hr' x ?_
    rcases hx with hx | hx
    · exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Or.inr List.mem_cons_self) Or.inl
    · exact Or.inr (List.mem_cons_of_mem _ hx)
  · rename_i s ss c cs q' k hk r hle hklen ih
    rw [smawkReduceAux_cons_cons]; dsimp only
    have hle2 : M₂ rows[(s :: ss).length - 1] s ≤ M₂ rows[(s :: ss).length - 1] c := by
      change M₂ r s ≤ M₂ r c
      rwa [← hM r (List.getElem_mem hk) s (Or.inl List.mem_cons_self),
        ← hM r (List.getElem_mem hk) c (Or.inr List.mem_cons_self)]
    split_ifs <;> try contradiction
    exact ih fun r' hr' x hx ↦ hM r' hr' x (hx.imp_right (List.mem_cons_of_mem _))
  · rename_i s ss c cs q' k hk r hle ih
    rw [smawkReduceAux_cons_cons]; dsimp only
    have hle2 : ¬ M₂ rows[(s :: ss).length - 1] s ≤ M₂ rows[(s :: ss).length - 1] c := by
      change ¬ M₂ r s ≤ M₂ r c
      rwa [← hM r (List.getElem_mem hk) s (Or.inl List.mem_cons_self),
        ← hM r (List.getElem_mem hk) c (Or.inr List.mem_cons_self)]
    split_ifs <;> try contradiction
    exact ih fun r' hr' x hx ↦ hM r' hr' x (hx.imp_left (List.mem_cons_of_mem _))
  · rw [smawkReduceAux_cons_cons]; dsimp only; split_ifs <;> first | contradiction | rfl

/-- `Optimization.smawkReduce` depends only on entries of `M` on `rows × cols`. -/
theorem smawkReduce_congr {ι κ α : Type*} [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {rows : List ι} {cols : List κ}
    (hM : ∀ r ∈ rows, ∀ c ∈ cols, M₁ r c = M₂ r c) :
    Optimization.smawkReduce M₁ rows cols = Optimization.smawkReduce M₂ rows cols := by
  rw [Optimization.smawkReduce_def, Optimization.smawkReduce_def]
  exact smawkReduceAux_congr fun r hr c hc ↦ hM r hr c (hc.elim (fun h ↦ by simp at h) id)

private lemma smawkInterpolate_pair {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (c0 : κ) (cs : List κ) (r0 r1 : ι) (m0 : κ) (ms : List κ) (q : ℕ) :
    Optimization.smawkInterpolate M (c0 :: cs) [r0, r1] (m0 :: ms) q =
      match Optimization.colsBetween m0
          ((c0 :: cs).getLast (List.cons_ne_nil c0 cs)) (c0 :: cs) with
      | [] => ([m0, m0], q)
      | s0 :: ss => let (m1, q') := Optimization.scanRowMin M r1 ss s0 q; ([m0, m1], q') := by
  rfl

/-- `Optimization.smawkInterpolate` depends only on entries of `M` on `rows × cols`. -/
theorem smawkInterpolate_congr {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {cols : List κ} {rows : List ι} {evenMins : List κ} {q : ℕ}
    (hM : ∀ r ∈ rows, ∀ c ∈ cols, M₁ r c = M₂ r c) :
    Optimization.smawkInterpolate M₁ cols rows evenMins q =
      Optimization.smawkInterpolate M₂ cols rows evenMins q := by
  fun_induction Optimization.smawkInterpolate M₁ cols rows evenMins q
  · rfl
  · rfl
  · subst ‹cols = []›; rfl
  · rename_i r0 r1 m0 ms q' c0 cs hcols sub hsub
    subst hcols; rw [smawkInterpolate_pair]
    have hsub' : Optimization.colsBetween m0
        ((c0 :: cs).getLast (List.cons_ne_nil c0 cs)) (c0 :: cs) = [] := hsub
    rw [hsub']
  · rename_i r0 r1 m0 ms q' c0 cs hcols sub s0 ss hsub m1 q'' hscan
    subst hcols; rw [smawkInterpolate_pair]
    have hsub' : Optimization.colsBetween m0
        ((c0 :: cs).getLast (List.cons_ne_nil c0 cs)) (c0 :: cs) = s0 :: ss := hsub
    rw [hsub']; dsimp only
    rw [← scanRowMin_congr q' fun x hx ↦ hM r1 (List.mem_cons_of_mem _ List.mem_cons_self) x
      (Optimization.colsBetween_subset _ _ _ (hsub' ▸ hx)), hscan]
  · rename_i r0 r1 r2 rs m0 m1 ms q' sub res1 q1 hscan tail q2 htail ih
    symm
    change (let sub := Optimization.colsBetween m0 m1 cols
      let (res1, q1) :=
        match sub with
        | [] => (m0, q')
        | s0 :: ss => Optimization.scanRowMin M₂ r1 ss s0 q'
      let (tail, q2) := Optimization.smawkInterpolate M₂ cols (r2 :: rs) (m1 :: ms) q1
      (m0 :: res1 :: tail, q2)) = _
    dsimp only
    have hq1_eq :
        (match Optimization.colsBetween m0 m1 cols with
          | [] => (m0, q')
          | s0 :: ss => Optimization.scanRowMin M₂ r1 ss s0 q') = (res1, q1) := by
      dsimp only [sub] at hscan; refine Eq.trans ?_ hscan
      cases hsub_eq : Optimization.colsBetween m0 m1 cols with
      | nil => rfl
      | cons s0 ss =>
        exact (scanRowMin_congr q' fun x hx ↦ hM r1 (List.mem_cons_of_mem _ List.mem_cons_self) x
          (Optimization.colsBetween_subset _ _ _ (hsub_eq ▸ hx))).symm
    have htail_eq := ih fun r hr c hc ↦
      hM r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) c hc
    rw [hq1_eq]; dsimp only; rw [← htail_eq, htail]
  · rfl
  · rename_i t _ _; rcases t with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, rs⟩⟩⟩ <;> rfl

private lemma smawk_cons_cons {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    (M : Matrix ι κ α) (r0 r1 : ι) (rs : List ι) (c0 : κ) (cs : List κ) :
    Optimization.smawk M (r0 :: r1 :: rs) (c0 :: cs) =
      let rows := r0 :: r1 :: rs
      let (redCols, q1) := Optimization.smawkReduce M rows (c0 :: cs)
      let (evenMins, q2) := Optimization.smawk M (Optimization.evenSublist rows) redCols
      let (allMins, q3) := Optimization.smawkInterpolate M redCols rows evenMins (q1 + q2)
      (allMins, q3) := by
  suffices h : ∀ rows cols, rows = r0 :: r1 :: rs → cols = c0 :: cs →
      Optimization.smawk M rows cols =
        let (redCols, q1) := Optimization.smawkReduce M (r0 :: r1 :: rs) (c0 :: cs)
        let (evenMins, q2) :=
          Optimization.smawk M (Optimization.evenSublist (r0 :: r1 :: rs)) redCols
        let (allMins, q3) :=
          Optimization.smawkInterpolate M redCols (r0 :: r1 :: rs) evenMins (q1 + q2)
        (allMins, q3) from h (r0 :: r1 :: rs) (c0 :: cs) rfl rfl
  intro rows cols h1 h2
  fun_induction Optimization.smawk M rows cols
  · simp at h1
  · simp at h2
  · simp at h1
  · rename_i r0' r1' rs' cols' _ rows_let redCols q1 hred evenMins q2 hev allMins q3 hinterp ih
    clear ih; have hrl : rows_let = r0' :: r1' :: rs' := rfl; rw [hrl] at hred hev hinterp
    rcases List.cons.inj h1 with ⟨rfl, h1'⟩; rcases List.cons.inj h1' with ⟨rfl, rfl⟩
    subst h2; dsimp only; rw [hred]; dsimp only; rw [hev]; dsimp only; rw [hinterp]

/-- **SMAWK Matrix Congruence**: `Optimization.smawk` depends only on entries of `M` on
`rows × cols`. -/
theorem smawk_congr {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {rows : List ι} {cols : List κ}
    (hM : ∀ r ∈ rows, ∀ c ∈ cols, M₁ r c = M₂ r c) :
    Optimization.smawk M₁ rows cols = Optimization.smawk M₂ rows cols := by
  fun_induction Optimization.smawk M₁ rows cols
  · rename_i cs
    suffices h : ∀ rows', rows' = [] → ([], 0) = Optimization.smawk M₂ rows' cs from h [] rfl
    intro rows' hr; fun_induction Optimization.smawk M₂ rows' cs <;> simp_all
  · rename_i rs _
    suffices h : ∀ cols', cols' = [] → ([], 0) = Optimization.smawk M₂ rs cols' from h [] rfl
    intro cols' hc; fun_induction Optimization.smawk M₂ rs cols' <;> simp_all
  · rename_i r c0 cs m q hscan
    have hs : Optimization.smawk M₂ [r] (c0 :: cs) =
        (let (m', q') := Optimization.scanRowMin M₂ r cs c0 0; ([m'], q')) := by
      suffices h : ∀ rows' cols', rows' = [r] → cols' = c0 :: cs →
          Optimization.smawk M₂ rows' cols' =
            (let (m', q') := Optimization.scanRowMin M₂ r cs c0 0; ([m'], q')) from
        h [r] (c0 :: cs) rfl rfl
      intro rows' cols' h1 h2; fun_induction Optimization.smawk M₂ rows' cols'
      · simp at h1
      · simp at h2
      · rcases List.cons.inj h1 with ⟨rfl, _⟩; rcases List.cons.inj h2 with ⟨rfl, rfl⟩; simp_all
      · simp at h1
    rw [hs, ← scanRowMin_congr 0 fun x hx ↦ hM r List.mem_cons_self x hx, hscan]
  · rename_i r0 r1 rs cols' hc rows' redCols q1 hred evenMins q2 hev allMins q3 hinterp ih
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hc
    rw [smawk_cons_cons]; dsimp only
    have hrows_eq : rows' = r0 :: r1 :: rs := rfl
    rw [hrows_eq] at hred hev hinterp ih
    have hred_sub : redCols ⊆ c0 :: cs := by
      have h := smawkReduce_subset M₁ (r0 :: r1 :: rs) (c0 :: cs); rwa [hred] at h
    have hev_eq := ih fun r hr c hc' ↦
      hM r ((Optimization.evenSublist_sublist (r0 :: r1 :: rs)).subset hr) c (hred_sub hc')
    have hinterp_eq :
        Optimization.smawkInterpolate M₁ redCols (r0 :: r1 :: rs) evenMins (q1 + q2) =
          Optimization.smawkInterpolate M₂ redCols (r0 :: r1 :: rs) evenMins (q1 + q2) :=
      smawkInterpolate_congr fun r hr c hc' ↦ hM r hr c (hred_sub hc')
    rw [← smawkReduce_congr hM, hred]; dsimp only
    rw [← hev_eq, hev]; dsimp only
    rw [← hinterp_eq, hinterp]

/-- `Optimization.smawkRowMinima` depends only on entries of `M` on `rows × cols`. -/
theorem smawkRowMinima_congr {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {rows : List ι} {cols : List κ}
    (hM : ∀ r ∈ rows, ∀ c ∈ cols, M₁ r c = M₂ r c) :
    Optimization.smawkRowMinima M₁ rows cols = Optimization.smawkRowMinima M₂ rows cols := by
  rw [Optimization.smawkRowMinima_def, Optimization.smawkRowMinima_def, smawk_congr hM]

/-- `Optimization.smawkQueries` depends only on entries of `M` on `rows × cols`. -/
theorem smawkQueries_congr {ι κ α : Type*} [LE κ] [DecidableLE κ] [LE α] [DecidableLE α]
    {M₁ M₂ : Matrix ι κ α} {rows : List ι} {cols : List κ}
    (hM : ∀ r ∈ rows, ∀ c ∈ cols, M₁ r c = M₂ r c) :
    Optimization.smawkQueries M₁ rows cols = Optimization.smawkQueries M₂ rows cols := by
  rw [Optimization.smawkQueries_def, Optimization.smawkQueries_def, smawk_congr hM]

private lemma dpMatrix_wClamp_congr {α : Type*} [Add α] (dp : ℕ → α) (w : ℕ → ℕ → α)
    {kMin n : ℕ} :
    let rows := Optimization.natRangeList kMin n
    ∀ r ∈ rows, ∀ c ∈ rows,
      Optimization.dpMatrix dp w kMin r c =
        Optimization.dpMatrix dp (wClamp w kMin n) kMin r c := by
  intro rows r hr c hc
  rw [Optimization.mem_natRangeList_iff] at hr hc
  rw [Optimization.dpMatrix_apply, Optimization.dpMatrix_apply]
  split_ifs
  · rw [wClamp_eq_self w hc.1 hc.2 hr.1 hr.2]
  · rfl

/-- Exact output length of `Optimization.smawkRowMinima` on `dpMatrix dp w kMin` when `w`
satisfies the quadrangle inequality on `[kMin, n]`. -/
theorem bounded_quadrangle_smawkRowMinima_length {α : Type*} [LinearOrder α] [AddCommMonoid α]
    [IsOrderedCancelAddMonoid α] {w : ℕ → ℕ → α} {kMin n : ℕ}
    (hw : ∀ ⦃a b c e : ℕ⦄,
      kMin ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ n → w a c + w b e ≤ w a e + w b c)
    (dp : ℕ → α) (hkn : kMin ≤ n) :
    (Optimization.smawkRowMinima (Optimization.dpMatrix dp w kMin)
      (Optimization.natRangeList kMin n) (Optimization.natRangeList kMin n)).length =
      n + 1 - kMin := by
  have hw' : Optimization.IsQuadrangle (wClamp w kMin n) := wClamp_isQuadrangle hkn hw
  rw [smawkRowMinima_congr (dpMatrix_wClamp_congr dp w),
    Optimization.smawkRowMinima_length (hw'.isTotallyMonotoneMin_dpMatrix dp kMin)
      (Optimization.natRangeList_pairwise kMin n) (Optimization.natRangeList_pairwise kMin n)
      (Optimization.natRangeList_ne_nil hkn), Optimization.natRangeList_length]

/-- **Bounded Quadrangle DP via SMAWK**: for any cost `w : ℕ → ℕ → α` satisfying the quadrangle
inequality on `[kMin, n]` with `kMin ≤ n`, running `smawk` on the unclamped matrix
`dpMatrix dp w kMin` over `natRangeList kMin n` returns exact row minima over `Finset.Icc kMin j`
and performs at most `24 * (n + 1 - kMin)` matrix-entry queries. -/
theorem bounded_quadrangle_dp_step_eq_smawk {α : Type*} [LinearOrder α] [AddCommMonoid α]
    [IsOrderedCancelAddMonoid α] {w : ℕ → ℕ → α} {kMin n : ℕ}
    (hw : ∀ ⦃a b c e : ℕ⦄,
      kMin ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ n → w a c + w b e ≤ w a e + w b c)
    (dp : ℕ → α) (hkn : kMin ≤ n) :
    let rows := Optimization.natRangeList kMin n
    let M := Optimization.dpMatrix dp w kMin
    let mins := Optimization.smawkRowMinima M rows rows
    mins.length = n + 1 - kMin ∧
    Optimization.smawkQueries M rows rows ≤ 24 * (n + 1 - kMin) ∧
    ∀ (j : ℕ) (hj1 : kMin ≤ j) (hj2 : j ≤ n),
      have hidx : j - kMin < mins.length := by
        rw [bounded_quadrangle_smawkRowMinima_length hw dp hkn]; omega
      let kStar := mins[j - kMin]
      (kMin ≤ kStar ∧ kStar ≤ j) ∧
      (∀ k ∈ Finset.Icc kMin j, dp kStar + w kStar j ≤ dp k + w k j) ∧
      dp kStar + w kStar j = (Finset.Icc kMin j).inf'
        ⟨kMin, Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩⟩ (fun k ↦ dp k + w k j) := by
  intro rows M mins
  have hw' : Optimization.IsQuadrangle (wClamp w kMin n) := wClamp_isQuadrangle hkn hw
  have hcongr := dpMatrix_wClamp_congr dp w (kMin := kMin) (n := n)
  have hTM' :
      Optimization.IsTotallyMonotoneMin (Optimization.dpMatrix dp (wClamp w kMin n) kMin) :=
    hw'.isTotallyMonotoneMin_dpMatrix dp kMin
  have hpw : rows.Pairwise (· < ·) := Optimization.natRangeList_pairwise kMin n
  have hne : rows ≠ [] := Optimization.natRangeList_ne_nil hkn
  have hq : Optimization.smawkQueries M rows rows ≤ 24 * (n + 1 - kMin) := by
    dsimp only [M, rows]; rw [smawkQueries_congr hcongr]
    have hq' := Optimization.smawkQueries_le hTM' hpw hpw hne
    rw [Optimization.natRangeList_length] at hq'; linarith
  refine ⟨bounded_quadrangle_smawkRowMinima_length hw dp hkn, hq, ?_⟩
  intro j hj1 hj2 hidx kStar
  have hstep := Optimization.quadrangle_dp_step_eq_smawk hw' dp hkn j hj1 hj2
  have hk_eq : kStar =
      (Optimization.smawkRowMinima (Optimization.dpMatrix dp (wClamp w kMin n) kMin)
        rows rows)[j - kMin]'(by
          rw [Optimization.smawkRowMinima_length hTM' hpw hpw hne,
            Optimization.natRangeList_length]; omega) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    exact congrArg (fun (l : List ℕ) ↦ l[j - kMin]?) (smawkRowMinima_congr hcongr)
  rcases hstep with ⟨hk_range, hk_opt, hk_inf⟩
  rw [← hk_eq] at hk_range hk_opt hk_inf
  rw [wClamp_eq_self w hk_range.1 (hk_range.2.trans hj2) hj1 hj2] at hk_opt hk_inf
  refine ⟨hk_range, fun k hk ↦ ?_, ?_⟩
  · have hkk := hk_opt k hk; rw [Finset.mem_Icc] at hk
    rwa [wClamp_eq_self w hk.1 (hk.2.trans hj2) hj1 hj2] at hkk
  · rw [hk_inf]; refine Finset.inf'_congr _ rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk; rw [wClamp_eq_self w hk.1 (hk.2.trans hj2) hj1 hj2]

/-- Total monotonicity of the `Fin d`-indexed DP transition matrix
`A^T[j, k] = DP[k] + C[k, j]` for sorted `X`. -/
theorem dpMatrix_intervalCost_isTotallyMonotoneMin {d : ℕ} {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) (dp : Fin d → ℝ) (kMin : Fin d) :
    Optimization.IsTotallyMonotoneMin
      (Optimization.dpMatrix dp (fun a b : Fin d ↦ intervalCost X a.1 b.1) kMin) :=
  (intervalCost_fin_isQuadrangle hX).isTotallyMonotoneMin_dpMatrix dp kMin

/-- Total monotonicity of the clamped `ℕ`-indexed DP transition matrix over `[kMin, d - 1]`
for sorted `X`. -/
theorem dpMatrix_wClamp_intervalCost_isTotallyMonotoneMin {d : ℕ} (hd : 0 < d)
    {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) (dp : ℕ → ℝ) (kMin : ℕ)
    (hkd : kMin ≤ d - 1) :
    Optimization.IsTotallyMonotoneMin
      (Optimization.dpMatrix dp (wClamp (intervalCost X) kMin (d - 1)) kMin) :=
  (wClamp_isQuadrangle (w := intervalCost X) hkd fun _ _ _ _ _ hab hbc hce hed ↦
    intervalCost_quadrangle hX hab hbc hce
      (lt_of_le_of_lt hed (Nat.sub_lt hd Nat.one_pos))).isTotallyMonotoneMin_dpMatrix dp kMin

end BoundedQuadrangleSMAWK

section QuiverAlgorithm

/-- Single-level SMAWK row-minima computation `K[i, ·]` for QUIVER (`alg:concdp`), calling
`Optimization.smawkRowMinima` directly on the unclamped matrix `dpMatrix dp (intervalCost X) 0`
over `natRangeList 0 (d - 1)`. -/
noncomputable def quiverRowMinima {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    List ℕ := by
  classical
  exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (intervalCost X) 0)
    (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

theorem quiverRowMinima_def {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (dp : ℕ → ℝ) :
    quiverRowMinima X dp = by
      classical
      exact Optimization.smawkRowMinima (Optimization.dpMatrix dp (intervalCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) := by
  rfl

/-- QUIVER dynamic programming table `DP[i, j]` computed via `quiverRowMinima`. -/
noncomputable def quiverDP {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, j => intervalCost X 0 j
  | i + 1, j =>
    let mins := quiverRowMinima X (quiverDP X i)
    let k := if h : j < mins.length then mins[j] else 0
    quiverDP X i k + intervalCost X k j

/-- Optimal predecessor index `K[i, j]` stored by QUIVER (`alg:concdp`). -/
noncomputable def quiverK {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | i + 1, j =>
    let mins := quiverRowMinima X (quiverDP X i)
    if h : j < mins.length then mins[j] else 0

@[simp]
theorem quiverDP_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    quiverDP X 2 j = intervalCost X 0 j := by
  rfl

theorem quiverDP_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    quiverDP X (i + 1) j =
      quiverDP X i (quiverK X (i + 1) j) + intervalCost X (quiverK X (i + 1) j) j := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

theorem quiverK_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) (j : ℕ) :
    quiverK X (i + 1) j =
      let mins := quiverRowMinima X (quiverDP X i)
      if h : j < mins.length then mins[j] else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

/-- QUIVER traceback reconstruction of the quantization set `Q` for budget `s` at index `j`. -/
noncomputable def quiverTrace {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ → Finset ℝ
  | 0, _ => ∅
  | 1, j => {xAt X j}
  | 2, j => {xAt X 0, xAt X j}
  | s + 1, j => insert (xAt X j) (quiverTrace X s (quiverK X (s + 1) j))

@[simp]
theorem quiverTrace_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    quiverTrace X 2 j = {xAt X 0, xAt X j} := by
  rfl

theorem quiverTrace_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    quiverTrace X (s + 1) j = insert (xAt X j) (quiverTrace X s (quiverK X (s + 1) j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; rfl

/-- Total number of transition-matrix entry queries performed by QUIVER up to level `s`. -/
noncomputable def quiverQueries {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | i + 1 =>
    quiverQueries X i + by
      classical
      exact Optimization.smawkQueries
        (Optimization.dpMatrix (quiverDP X i) (intervalCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1))

@[simp]
theorem quiverQueries_two {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    quiverQueries X 2 = 0 := by
  rfl

theorem quiverQueries_succ {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) {i : ℕ} (hi : 2 ≤ i) :
    quiverQueries X (i + 1) =
      quiverQueries X i + by
        classical
        exact Optimization.smawkQueries
          (Optimization.dpMatrix (quiverDP X i) (intervalCost X) 0)
          (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; rfl

private lemma intervalCost_quadrangle_pred {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)}
    (hX : Monotone X) :
    ∀ ⦃a b c e : ℕ⦄, 0 ≤ a → a ≤ b → b ≤ c → c ≤ e → e ≤ d - 1 →
      intervalCost X a c + intervalCost X b e ≤ intervalCost X a e + intervalCost X b c :=
  fun _ _ _ _ _ hab hbc hce hed ↦
    intervalCost_quadrangle hX hab hbc hce (lt_of_le_of_lt hed (Nat.sub_lt hd Nat.one_pos))

/-- Correctness of one QUIVER SMAWK step `quiverK X (i + 1) j` for sorted `X`, `2 ≤ i`, and
`j < d`. -/
theorem quiverK_spec {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {i j : ℕ} (hi : 2 ≤ i) (hj : j < d) :
    quiverK X (i + 1) j ≤ j ∧
      (∀ k ∈ Finset.Icc 0 j,
        quiverDP X i (quiverK X (i + 1) j) + intervalCost X (quiverK X (i + 1) j) j ≤
          quiverDP X i k + intervalCost X k j) ∧
      quiverDP X (i + 1) j =
        (Finset.Icc 0 j).inf' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
          (fun k ↦ quiverDP X i k + intervalCost X k j) := by
  classical
  have hd : 0 < d := Nat.zero_lt_of_lt hj
  have hstep := bounded_quadrangle_dp_step_eq_smawk
    (intervalCost_quadrangle_pred hd hX) (quiverDP X i) (Nat.zero_le (d - 1))
  rcases hstep with ⟨hlen, _, hmin⟩
  obtain ⟨hk_range, hk_opt, hk_inf⟩ := hmin j (Nat.zero_le j) (Nat.le_pred_of_lt hj)
  have hlen' : (quiverRowMinima X (quiverDP X i)).length = d - 1 + 1 - 0 := by
    rw [quiverRowMinima_def]; exact hlen
  have hjl : j < (quiverRowMinima X (quiverDP X i)).length := by omega
  have hk_eq : quiverK X (i + 1) j =
      (Optimization.smawkRowMinima
        (Optimization.dpMatrix (quiverDP X i) (intervalCost X) 0)
        (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)))[j - 0]'(by
          omega) := by
    rw [quiverK_succ X hi j]; dsimp only; split_ifs
    · simp only [quiverRowMinima_def, Nat.sub_zero]
  rw [← hk_eq] at hk_range hk_opt hk_inf
  refine ⟨hk_range.2, hk_opt, ?_⟩
  rw [quiverDP_succ X hi j, hk_inf]

/-- Equivalence between `quiverDP X i j` and the exact dynamic program `dpMSE X i j` for all
sorted `X`, budgets `2 ≤ i`, and coordinates `j < d`. -/
theorem quiverDP_eq_dpMSE {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X) :
    ∀ {i j : ℕ}, 2 ≤ i → j < d → quiverDP X i j = dpMSE X i j := by
  intro i j hi hj
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
  induction m generalizing j with
  | zero => rw [quiverDP_two, dpMSE_two]
  | succ m ih =>
    have hi2 : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, (quiverK_spec hX hi2 hj).2.2,
      dpMSE_succ_eq_inf' X hi2 j]
    exact Finset.inf'_congr _ rfl fun k hk ↦ by
      rw [ih (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hj)]

/-- Optimality equivalence of QUIVER: for nonempty sorted `X` and `2 ≤ s`,
`quiverDP X s (d - 1) = optMSE X s`. -/
theorem quiverDP_eq_optMSE {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s : ℕ} (hs : 2 ≤ s) :
    quiverDP X s (d - 1) = optMSE X s := by
  rw [quiverDP_eq_dpMSE hX hs (Nat.sub_lt hd Nat.one_pos), dpMSE_eq_optMSE hd hX hs]

/-- Cardinality bound `(quiverTrace X s j).card ≤ s` for `2 ≤ s`. -/
theorem quiverTrace_card_le {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    ∀ (s j : ℕ), 2 ≤ s → (quiverTrace X s j).card ≤ s := by
  intro s j hs
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; clear hs
  induction m generalizing j with
  | zero => rw [quiverTrace_two]; exact (Finset.card_insert_le _ _).trans (by simp)
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, quiverTrace_succ X (by omega : 2 ≤ m + 2)]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

private lemma asqMSE_prefix_insert_le {d : ℕ} {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {k j : ℕ} (hkj : k ≤ j) (hjd : j < d) {Q : Finset ℝ}
    (hx0 : xAt X 0 ∈ Q) (hxk : xAt X k ∈ Q) :
    (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant (insert (xAt X j) Q) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (insert (xAt X j) Q) (X ℓ)) else 0) ≤
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q (X ℓ)) else 0) +
        intervalCost X k j := by
  let Q' := insert (xAt X j) Q
  have hsum_split :
      (∑ ℓ : Fin d, if ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) =
      (∑ ℓ : Fin d, if ℓ.1 ≤ k then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) +
      (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then
        (upperQuant Q' (X ℓ) - X ℓ) * (X ℓ - lowerQuant Q' (X ℓ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ.1 ≤ k <;> by_cases h2 : ℓ.1 ≤ j
    · simp [h1, h2]
    · exact False.elim (h2 (h1.trans hkj))
    · simp [h1, h2, Nat.lt_of_not_ge h1]
    · simp [h1, h2]
  rw [hsum_split]
  refine add_le_add (Finset.sum_le_sum fun ℓ _ ↦ ?_) ?_
  · split_ifs with hℓk
    · have h0X : xAt X 0 ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt
      have hXk : X ℓ ≤ xAt X k := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓk (lt_of_le_of_lt hkj hjd)
      have hsub : Q ⊆ Q' := Finset.subset_insert _ _
      have hlow1 : ∃ q ∈ Q, q ≤ X ℓ := ⟨xAt X 0, hx0, h0X⟩
      have hupp1 : ∃ q ∈ Q, X ℓ ≤ q := ⟨xAt X k, hxk, hXk⟩
      exact mul_le_mul (sub_le_sub_right (upperQuant_le_upperQuant_of_subset hsub hupp1) _)
        (sub_le_sub_left (lowerQuant_le_lowerQuant_of_subset hsub hlow1) _)
        (sub_nonneg.mpr (lowerQuant_le ⟨xAt X 0, hsub hx0, h0X⟩))
        (sub_nonneg.mpr (le_upperQuant hupp1))
    · exact le_rfl
  · rw [intervalCost_eq_Ioc X hkj]
    have h_ioc :
        (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0) =
          ∑ ℓ ∈ Finset.Ioc k j, (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) := by
      have h1 :
          (∑ ℓ : Fin d, if k < ℓ.1 ∧ ℓ.1 ≤ j then (xAt X j - X ℓ) * (X ℓ - xAt X k) else 0) =
            ∑ ℓ ∈ Finset.range d, if k < ℓ ∧ ℓ ≤ j then
              (xAt X j - xAt X ℓ) * (xAt X ℓ - xAt X k) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [xAt_of_lt X ℓ.isLt]
      rw [h1, ← Finset.sum_filter]
      have hfilt : (Finset.range d).filter (fun ℓ ↦ k < ℓ ∧ ℓ ≤ j) = Finset.Ioc k j := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt h.2 hjd, h⟩⟩
      rw [hfilt]
    rw [← h_ioc]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    split_ifs with hℓ
    · have hkX : xAt X k ≤ X ℓ := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ.1.le ℓ.isLt
      have hXj : X ℓ ≤ xAt X j := by
        rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX hℓ.2 hjd
      have hxk_mem : xAt X k ∈ Q' := Finset.mem_insert_of_mem hxk
      exact mul_le_mul (sub_le_sub_right (upperQuant_le (Finset.mem_insert_self _ _) hXj) _)
        (sub_le_sub_left (le_lowerQuant hxk_mem hkX) _)
        (sub_nonneg.mpr (lowerQuant_le ⟨xAt X k, hxk_mem, hkX⟩)) (sub_nonneg.mpr hXj)
    · exact le_rfl

/-- **Correctness of QUIVER Traceback**: for nonempty sorted `X` and `2 ≤ s`,
`quiverTrace X s (d - 1)` is a covering subset of `coordSet X` of size at most `s` attaining
`optMSE X s`. -/
theorem quiverTrace_correct {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s : ℕ} (hs : 2 ≤ s) :
    quiverTrace X s (d - 1) ⊆ coordSet X ∧
      (quiverTrace X s (d - 1)).card ≤ s ∧
      IsCoveringQ (quiverTrace X s (d - 1)) X ∧
      asqMSE (quiverTrace X s (d - 1)) X = optMSE X s := by
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  have h_inv : ∀ (i : ℕ), 2 ≤ i → ∀ (j : ℕ), j < d →
      quiverTrace X i j ⊆ coordSet X ∧
        xAt X 0 ∈ quiverTrace X i j ∧ xAt X j ∈ quiverTrace X i j ∧
        (∑ ℓ : Fin d, if ℓ.1 ≤ j then
          (upperQuant (quiverTrace X i j) (X ℓ) - X ℓ) *
            (X ℓ - lowerQuant (quiverTrace X i j) (X ℓ)) else 0) ≤ quiverDP X i j := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩; clear hi
    induction m with
    | zero =>
      intro j hj
      rw [quiverTrace_two, quiverDP_two]
      have hsub : ({xAt X 0, xAt X j} : Finset ℝ) ⊆ coordSet X := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [xAt_of_lt X hd]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
        · rw [Finset.mem_singleton.mp hq, xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
      have h0 := asqMSE_prefix_insert_le hX (Nat.zero_le j) hj
        (Finset.mem_singleton_self (xAt X 0)) (Finset.mem_singleton_self (xAt X 0))
      have hpair : insert (xAt X j) ({xAt X 0} : Finset ℝ) = {xAt X 0, xAt X j} := by
        ext x; simp [or_comm]
      have hzero : (∑ ℓ : Fin d, if ℓ.1 ≤ 0 then
          (upperQuant {xAt X 0} (X ℓ) - X ℓ) *
            (X ℓ - lowerQuant {xAt X 0} (X ℓ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · have hℓ_fin : ℓ = ⟨0, hd⟩ := Fin.ext (show ℓ.1 = 0 by omega)
          have hX0 : X ℓ = xAt X 0 := by rw [hℓ_fin, xAt_of_lt X hd]
          simp [hX0]
        · rfl
      rw [hpair, hzero, zero_add] at h0
      exact ⟨hsub, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h0⟩
    | succ m ih =>
      intro j hj
      have hi2 : 2 ≤ m + 2 := by omega
      obtain ⟨hkj, _, _⟩ := quiverK_spec hX hi2 hj
      obtain ⟨hsub_k, hx0_k, hxk_k, hsum_k⟩ := ih (quiverK X (m + 3) j) (lt_of_le_of_lt hkj hj)
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, quiverTrace_succ X hi2 j,
        quiverDP_succ X hi2 j]
      refine ⟨fun q hq ↦ ?_, Finset.mem_insert_of_mem hx0_k, Finset.mem_insert_self _ _, ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [xAt_of_lt X hj]; exact mem_coordSet_iff.mpr ⟨_, rfl⟩
        · exact hsub_k hq
      · linarith [asqMSE_prefix_insert_le hX hkj hj hx0_k hxk_k]
  obtain ⟨hsub, hx0, hxd, hsum⟩ := h_inv s hs (d - 1) hd1
  have hcov : IsCoveringQ (quiverTrace X s (d - 1)) X := isCoveringQ_iff.mpr fun ℓ ↦
    ⟨⟨xAt X 0, hx0, by rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.zero_le ℓ.1) ℓ.isLt⟩,
      ⟨xAt X (d - 1), hxd,
        by rw [← xAt_of_lt X ℓ.isLt]; exact xAt_monotone hX (Nat.le_pred_of_lt ℓ.isLt) hd1⟩⟩
  have h_eq :
      (∑ ℓ : Fin d, if ℓ.1 ≤ d - 1 then
        (upperQuant (quiverTrace X s (d - 1)) (X ℓ) - X ℓ) *
          (X ℓ - lowerQuant (quiverTrace X s (d - 1)) (X ℓ)) else 0) =
        asqMSE (quiverTrace X s (d - 1)) X := by
    rw [asqMSE_def]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hℓ
    · rfl
    · exact False.elim (hℓ (Nat.le_pred_of_lt ℓ.isLt))
  rw [h_eq, quiverDP_eq_optMSE hd hX hs] at hsum
  have hcard := quiverTrace_card_le X s (d - 1) hs
  exact ⟨hsub, hcard, hcov, le_antisymm hsum (optMSE_le hcard hcov)⟩

/-- **Linear Query Complexity of QUIVER**: for nonempty sorted `X` and `2 ≤ s`, QUIVER
performs at most `24 * d * (s - 2)` transition-matrix queries across the `s - 2` DP levels. -/
theorem quiverQueries_le {d : ℕ} (hd : 0 < d) {X : EuclideanSpace ℝ (Fin d)} (hX : Monotone X)
    {s : ℕ} (hs : 2 ≤ s) :
    quiverQueries X s ≤ 24 * d * (s - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩; clear hs
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : 2 ≤ m + 2 := by omega
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, quiverQueries_succ X hi]
    have hstep : by
          classical
          exact Optimization.smawkQueries
            (Optimization.dpMatrix (quiverDP X (m + 2)) (intervalCost X) 0)
            (Optimization.natRangeList 0 (d - 1)) (Optimization.natRangeList 0 (d - 1)) ≤
          24 * (d - 1 + 1 - 0) := by
      classical
      exact (bounded_quadrangle_dp_step_eq_smawk
        (intervalCost_quadrangle_pred hd hX) (quiverDP X (m + 2)) (Nat.zero_le (d - 1))).2.1
    rw [show d - 1 + 1 - 0 = d by omega] at hstep
    rw [show m + 2 - 2 = m by omega] at ih
    rw [show m + 1 + 2 - 2 = m + 1 by omega]
    exact (Nat.add_le_add ih hstep).trans_eq (by ring)

end QuiverAlgorithm

end Papers.arxiv_2402_03158

end
