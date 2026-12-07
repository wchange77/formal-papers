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

public import Papers.arxiv_2104_13556.CodingPrimitives

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Concentration and Linear $\mathbb{F}_2$ Erasure Coding Primitives

Provides the probabilistic concentration inequalities on product `PMF`s and probabilistic-method
random linear $\mathbb{F}_2$ coding existence lemmas used in the operational achievability proofs
for Section V of Alireza Vahid, *Topological Content Delivery with Feedback and Random Receiver
Cache* (`arXiv:2104.13556v1`).

## Main declarations

- Chebyshev concentration on i.i.d. product `PMF`s:
  `Papers.arxiv_2104_13556.pmf_pi_chebyshev_indicator`,
  `Papers.arxiv_2104_13556.pmf_pi_chebyshev_upper`,
  `Papers.arxiv_2104_13556.pmf_pi_chebyshev_lower`.
- Linear $\mathbb{F}_2$ coding primitives:
  `Papers.arxiv_2104_13556.matVecMul`,
  `Papers.arxiv_2104_13556.countState`,
  `Papers.arxiv_2104_13556.exists_linearBroadcastMatrix`,
  `Papers.arxiv_2104_13556.exists_linearMACWithSideInfo`,
  `Papers.arxiv_2104_13556.exists_linearSuperpositionCode`,
  `Papers.arxiv_2104_13556.exists_linearNoCacheMACCode`.

## Source correspondence

In `main.tex`:
- Section V.B (``, lines 568–693): concentration of empirical
  cache and topology counts (`pmf_pi_chebyshev_indicator`, `pmf_pi_chebyshev_upper`,
  `pmf_pi_chebyshev_lower`) and linear $\mathbb{F}_2$ multicast/superposition erasure coding
  primitives (`exists_linearBroadcastMatrix`, `exists_linearMACWithSideInfo`,
  `exists_linearSuperpositionCode`, `exists_linearNoCacheMACCode`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2104_13556

/-! ### Chebyshev concentration on product PMFs -/

section ChebyshevConcentration

private lemma pmf_pi_splitAt {ι α : Type*} [Fintype ι] [DecidableEq ι] (p : PMF α) (s : ι)
    (a : α) (y : ∀ _ : {j : ι // j ≠ s}, α) :
    PMF.pi (fun _ : ι ↦ p) ((Equiv.piSplitAt s (fun _ : ι ↦ α)).symm (a, y)) =
      p a * PMF.pi (fun _ : {j : ι // j ≠ s} ↦ p) y := by
  rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hs : (Equiv.piSplitAt s (fun _ : ι ↦ α)).symm (a, y) s = a := by simp
  rw [hs]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase s)]
  let esub : ↥(Finset.univ.erase s) ≃ {j : ι // j ≠ s} :=
    { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.1 j.2).1⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  exact Finset.prod_congr rfl fun j _ ↦ by
    have hj : (Equiv.piSplitAt s (fun _ : ι ↦ α)).symm (a, y) j.1 = y j := by simp [j.2]
    simpa [esub] using congrArg p hj

private lemma sum_pmf_pi_one_coord {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : PMF α) (s : ι) (f : α → ℝ) :
    (∑ x : ι → α, (PMF.pi (fun _ : ι ↦ p) x).toReal * f (x s)) =
      ∑ a : α, (p a).toReal * f a := by
  let e := (Equiv.piSplitAt s (fun _ : ι ↦ α)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ y : ∀ _ : {j : ι // j ≠ s}, α,
      (PMF.pi (fun _ : ι ↦ p) (e (a, y))).toReal * f (e (a, y) s) =
        ((p a).toReal * f a) * (PMF.pi (fun _ : {j : ι // j ≠ s} ↦ p) y).toReal := fun y ↦ by
    have hs : e (a, y) s = a := by simp [e]
    rw [hs, pmf_pi_splitAt, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {j : ι // j ≠ s} ↦ p)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pmf_pi_two_coords {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : PMF α) {s r : ι} (hsr : r ≠ s) (f g : α → ℝ) :
    (∑ x : ι → α, (PMF.pi (fun _ : ι ↦ p) x).toReal * (f (x s) * g (x r))) =
      (∑ a : α, (p a).toReal * f a) * (∑ b : α, (p b).toReal * g b) := by
  let e := (Equiv.piSplitAt s (fun _ : ι ↦ α)).symm
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ y : ∀ _ : {j : ι // j ≠ s}, α,
      (PMF.pi (fun _ : ι ↦ p) (e (a, y))).toReal * (f (e (a, y) s) * g (e (a, y) r)) =
        ((p a).toReal * f a) *
          ((PMF.pi (fun _ : {j : ι // j ≠ s} ↦ p) y).toReal * g (y ⟨r, hsr⟩)) := fun y ↦ by
    have hs : e (a, y) s = a := by simp [e]
    have hr : e (a, y) r = y ⟨r, hsr⟩ := by simp [e, hsr]
    rw [hs, hr, pmf_pi_splitAt, ENNReal.toReal_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  exact sum_pmf_pi_one_coord p (⟨r, hsr⟩ : {j : ι // j ≠ s}) g

/-- Two-sided Chebyshev concentration bound for the empirical count of an event `S` under an
i.i.d. product PMF `PMF.pi (fun _ : Fin N ↦ p)`. -/
theorem pmf_pi_chebyshev_indicator {α : Type*} [Fintype α] (p : PMF α)
    (S : α → Prop) [DecidablePred S] (N : ℕ) {t_dev : ℝ} (ht : 0 < t_dev) :
    let q := ∑ a : α with S a, (p a).toReal
    (∑ x : Fin N → α with t_dev ≤ |((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) -
        (N : ℝ) * q|,
      (PMF.pi (fun _ : Fin N ↦ p) x).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) := by
  intro q
  let f : α → ℝ := fun a ↦ (if S a then (1 : ℝ) else 0) - q
  have hmean : ∑ a : α, (p a).toReal * f a = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]; exact sub_self q
  have hvar : ∑ a : α, (p a).toReal * (f a) ^ 2 = q * (1 - q) := by
    have hsplit : ∀ a : α, (p a).toReal * (f a) ^ 2 =
        (if S a then (p a).toReal * (1 - q) ^ 2 else 0) +
        (if ¬ S a then (p a).toReal * q ^ 2 else 0) := fun a ↦ by dsimp only [f]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
    have hcompl : (∑ a : α with ¬ S a, (p a).toReal) = 1 - q := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ S (fun a ↦ (p a).toReal)
      rw [p.sum_toReal_eq_one] at h; linarith
    rw [hcompl]; ring
  have hsum_f : ∀ x : Fin N → α, (∑ s : Fin N, f (x s)) =
      ((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) - (N : ℝ) * q := fun x ↦ by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hEsq : (∑ x : Fin N → α, (PMF.pi (fun _ : Fin N ↦ p) x).toReal *
      (∑ s : Fin N, f (x s)) ^ 2) = (N : ℝ) * (q * (1 - q)) := by
    have hexp : ∀ x : Fin N → α, (PMF.pi (fun _ : Fin N ↦ p) x).toReal *
        (∑ s : Fin N, f (x s)) ^ 2 =
        ∑ s : Fin N, ∑ r : Fin N, (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (f (x s) * f (x r)) :=
      fun x ↦ by rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    trans ∑ s : Fin N, ∑ r : Fin N,
        ∑ x : Fin N → α, (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (f (x s) * f (x r))
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hrow : ∀ s : Fin N,
        (∑ r : Fin N, ∑ x : Fin N → α,
          (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (f (x s) * f (x r))) = q * (1 - q) := fun s ↦ by
      rw [Finset.sum_eq_single s]
      · simp_rw [← sq]; rw [sum_pmf_pi_one_coord p s (fun a ↦ (f a) ^ 2), hvar]
      · intro r _ hrs; rw [sum_pmf_pi_two_coords p hrs f f, hmean, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ s))
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmarkov : t_dev ^ 2 * (∑ x : Fin N → α with t_dev ≤
      |((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) - (N : ℝ) * q|,
        (PMF.pi (fun _ : Fin N ↦ p) x).toReal) ≤ (N : ℝ) / 4 := by
    rw [Finset.mul_sum]
    calc (∑ x : Fin N → α with t_dev ≤
            |((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) - (N : ℝ) * q|,
            t_dev ^ 2 * (PMF.pi (fun _ : Fin N ↦ p) x).toReal)
        ≤ ∑ x : Fin N → α with t_dev ≤
            |((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) - (N : ℝ) * q|,
            (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (∑ s : Fin N, f (x s)) ^ 2 :=
          Finset.sum_le_sum fun x hx ↦ by
            rw [mul_comm (t_dev ^ 2), hsum_f x]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [← sq_abs (((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) - (N : ℝ) * q)]
            exact pow_le_pow_left₀ ht.le (Finset.mem_filter.1 hx).2 2
      _ ≤ ∑ x : Fin N → α, (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (∑ s : Fin N, f (x s)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      _ = (N : ℝ) * (q * (1 - q)) := hEsq
      _ ≤ (N : ℝ) / 4 := by
          have hq4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Upper-tail Chebyshev concentration corollary for empirical counts on `PMF.pi`. -/
theorem pmf_pi_chebyshev_upper {α : Type*} [Fintype α] (p : PMF α)
    (S : α → Prop) [DecidablePred S] (N : ℕ) {t_dev : ℝ} (ht : 0 < t_dev) :
    let q := ∑ a : α with S a, (p a).toReal
    (∑ x : Fin N → α with (N : ℝ) * q + t_dev ≤
        ((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ),
      (PMF.pi (fun _ : Fin N ↦ p) x).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) := by
  intro q
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ x,
    (by linarith [(Finset.mem_filter.1 hx).2] : t_dev ≤ _).trans (le_abs_self _)⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (pmf_pi_chebyshev_indicator p S N ht)

/-- Lower-tail Chebyshev concentration corollary for empirical counts on `PMF.pi`. -/
theorem pmf_pi_chebyshev_lower {α : Type*} [Fintype α] (p : PMF α)
    (S : α → Prop) [DecidablePred S] (N : ℕ) {t_dev : ℝ} (ht : 0 < t_dev) :
    let q := ∑ a : α with S a, (p a).toReal
    (∑ x : Fin N → α with ((Finset.univ.filter fun s : Fin N ↦ S (x s)).card : ℝ) ≤
        (N : ℝ) * q - t_dev,
      (PMF.pi (fun _ : Fin N ↦ p) x).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) := by
  intro q
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ x,
    (by linarith [(Finset.mem_filter.1 hx).2] : t_dev ≤ -(_)).trans (neg_le_abs _)⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (pmf_pi_chebyshev_indicator p S N ht)

end ChebyshevConcentration

/-! ### Linear $\mathbb{F}_2$ erasure coding lemmas (probabilistic method) -/

section LinearF2Coding

/-- Matrix-vector product $(A u)_t = \sum_{j \in \mathrm{Fin}\,k} A_{t,j} u_j$ over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$. -/
def matVecMul {N k : ℕ} (A : Fin N → Fin k → ZMod 2) (u : Fin k → ZMod 2) (t : Fin N) : ZMod 2 :=
  ∑ j : Fin k, A t j * u j
lemma matVecMul_def {N k : ℕ} (A : Fin N → Fin k → ZMod 2) (u : Fin k → ZMod 2) (t : Fin N) :
    matVecMul A u t = ∑ j : Fin k, A t j * u j := by rfl
@[simp, grind =] theorem matVecMul_zero {N k : ℕ} (A : Fin N → Fin k → ZMod 2) (t : Fin N) :
    matVecMul A 0 t = 0 := by simp [matVecMul_def]
theorem matVecMul_add {N k : ℕ} (A : Fin N → Fin k → ZMod 2) (u v : Fin k → ZMod 2) (t : Fin N) :
    matVecMul A (u + v) t = matVecMul A u t + matVecMul A v t := by
  simp [matVecMul_def, mul_add, Finset.sum_add_distrib]

/-- Number of time slots $t \in \mathrm{Fin}\,N$ where channel trajectory `G` realizes state
`g₀`. -/
def countState {N : ℕ} (G : Fin N → ChannelState) (g₀ : ChannelState) : ℕ :=
  (Finset.univ.filter fun t : Fin N ↦ G t = g₀).card
lemma countState_def {N : ℕ} (G : Fin N → ChannelState) (g₀ : ChannelState) :
    countState G g₀ = (Finset.univ.filter fun t : Fin N ↦ G t = g₀).card := by rfl

private lemma card_dot_eq_const {k : ℕ} {u : Fin k → ZMod 2} (hu : u ≠ 0) (c : ZMod 2) :
    2 * (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ (∑ j : Fin k, r j * u j) = c).card =
      Fintype.card (Fin k → ZMod 2) := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, u j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have hu1 : u j₀ = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hj₀
  let flip (r : Fin k → ZMod 2) : Fin k → ZMod 2 := Function.update r j₀ (r j₀ + 1)
  have hff : ∀ r, flip (flip r) = r := fun r ↦ funext fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp only [flip, Function.update_self]
      exact (by decide : ∀ x : ZMod 2, x + 1 + 1 = x) (r j)
    · simp [flip, hj]
  have hflip_ne : ∀ r : Fin k → ZMod 2,
      (∑ j : Fin k, r j * u j) = c ↔ (∑ j : Fin k, flip r j * u j) ≠ c := fun r ↦ by
    have hrest : ∑ j ∈ Finset.univ.erase j₀, flip r j * u j =
        ∑ j ∈ Finset.univ.erase j₀, r j * u j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [flip, (Finset.mem_erase.1 hj).1]
    have hdot : (∑ j : Fin k, flip r j * u j) = (∑ j : Fin k, r j * u j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hrest]
      simp only [flip, Function.update_self, hu1, mul_one]; ring
    rw [hdot]; exact (by decide : ∀ x y : ZMod 2, x = y ↔ x + 1 ≠ y) _ c
  have hcard_eq : (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ (∑ j : Fin k, r j * u j) = c).card =
      (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ (∑ j : Fin k, r j * u j) ≠ c).card :=
    Finset.card_bij (fun r _ ↦ flip r)
      (fun r hr ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hflip_ne r).1 (Finset.mem_filter.1 hr).2⟩)
      (fun r₁ _ r₂ _ h ↦ by have := congrArg flip h; rwa [hff, hff] at this)
      (fun r hr ↦ ⟨flip r, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hflip_ne (flip r)).2 (by rw [hff]; exact (Finset.mem_filter.1 hr).2)⟩, hff r⟩)
  have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : Fin k → ZMod 2 ↦ (∑ j : Fin k, r j * u j) = c) (f := fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at htot
  rw [← hcard_eq, ← two_mul] at htot; exact htot

private lemma card_prod_half_left {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ∀ b : β, 2 * (Finset.univ.filter fun a : α ↦ P a b).card = Fintype.card α) :
    2 * (Finset.univ.filter fun x : α × β ↦ P x.1 x.2).card = Fintype.card (α × β) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum,
    Fintype.card_prod]
  have hrow : ∀ b : β, 2 * (∑ a : α, if P a b then 1 else 0) = Fintype.card α := fun b ↦ by
    rw [← Finset.card_filter]; exact h b
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma card_prod_half_right {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ∀ a : α, 2 * (Finset.univ.filter fun b : β ↦ P a b).card = Fintype.card β) :
    2 * (Finset.univ.filter fun x : α × β ↦ P x.1 x.2).card = Fintype.card (α × β) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod]
  have hrow : ∀ a : α, 2 * (∑ b : β, if P a b then 1 else 0) = Fintype.card β := fun a ↦ by
    rw [← Finset.card_filter]; exact h a
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma prob_pi_forall_mem_eq {Row : Type*} [Fintype Row] [Nonempty Row]
    (N : ℕ) (S : Finset (Fin N)) (P : Fin N → Row → Prop) [∀ t r, Decidable (P t r)]
    (hP : ∀ t ∈ S, 2 * (Finset.univ.filter (P t)).card = Fintype.card Row) :
    ((Finset.univ.filter fun M : Fin N → Row ↦ ∀ t ∈ S, P t (M t)).card : ℝ) /
      (Fintype.card (Fin N → Row) : ℝ) = 1 / (2 : ℝ) ^ S.card := by
  have hfilt : (Finset.univ.filter fun M : Fin N → Row ↦ ∀ t ∈ S, P t (M t)) =
      Fintype.piFinset (fun t : Fin N ↦
        if t ∈ S then Finset.univ.filter (P t) else Finset.univ) := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h t ↦ by split_ifs with ht <;> simp [h, ht], fun h t ht ↦ by simpa [ht] using h t⟩
  rw [hfilt, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  have hRpos : (Fintype.card Row : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Nat.cast_prod, Nat.cast_pow,
    show (Fintype.card Row : ℝ) ^ N = ∏ _t : Fin N, (Fintype.card Row : ℝ) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_div_distrib]
  have hterm : ∀ t : Fin N,
      ((if t ∈ S then Finset.univ.filter (P t) else Finset.univ).card : ℝ) /
        (Fintype.card Row : ℝ) = if t ∈ S then (1 / 2 : ℝ) else 1 := fun t ↦ by
    split_ifs with ht
    · have h2 : 2 * ((Finset.univ.filter (P t)).card : ℝ) = (Fintype.card Row : ℝ) := by
        exact_mod_cast hP t ht
      field_simp; linarith
    · rw [Finset.card_univ, div_self hRpos]
  simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, one_div_pow]

private lemma not_injective_iff_exists_ker {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (hf : ∀ x y, f (x - y) = f x - f y) :
    ¬ Function.Injective f ↔ ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  have hf0 : f 0 = 0 := by simpa using hf 0 0
  refine ⟨fun hni ↦ ?_, fun ⟨v, hv, hfv⟩ hinj ↦ hv (hinj (by rw [hfv, hf0]))⟩
  unfold Function.Injective at hni; push Not at hni
  rcases hni with ⟨x, y, hxy, hne⟩; exact ⟨x - y, sub_ne_zero.2 hne, by rw [hf, hxy, sub_self]⟩

private lemma uniform_prob_filter {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α with P a, (PMF.uniformFintype α a).toReal) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma prob_uniform_or_le {α : Type*} [Fintype α] [Nonempty α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ a : α with P a ∨ Q a, (PMF.uniformFintype α a).toReal) ≤
      (∑ a : α with P a, (PMF.uniformFintype α a).toReal) +
      (∑ a : α with Q a, (PMF.uniformFintype α a).toReal) := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ by by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

private lemma prob_uniform_of_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) (P : α → Prop) (Q : β → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a ↔ Q (e a)) :
    (∑ a : α with P a, (PMF.uniformFintype α a).toReal) =
      (∑ b : β with Q b, (PMF.uniformFintype β b).toReal) := by
  simp only [uniform_prob_filter, Fintype.card_congr e]; congr 2
  exact Finset.card_bij (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (hPQ a).1 (Finset.mem_filter.1 ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hPQ (e.symm b)).2 (by simpa using (Finset.mem_filter.1 hb).2)⟩,
      e.apply_symm_apply b⟩)

private lemma prob_uniform_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (P : α → Prop) [DecidablePred P] :
    (∑ x : α × β with P x.1, (PMF.uniformFintype (α × β) x).toReal) =
      (∑ a : α with P a, (PMF.uniformFintype α a).toReal) := by
  simp only [uniform_prob_filter, Fintype.card_prod, Nat.cast_mul]
  rw [show (Finset.univ.filter fun x : α × β ↦ P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) by ext ⟨a, b⟩; simp,
    Finset.card_product, Finset.card_univ, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

private lemma exists_uniform_bad_le {M Γ : Type*} [Fintype M] [Nonempty M] [Fintype Γ]
    (P_G : PMF Γ) (goodG : Γ → Prop) (bad : M → Γ → Prop)
    [DecidablePred goodG] [∀ m g, Decidable (bad m g)] {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ G, goodG G → (∑ m : M with bad m G, (PMF.uniformFintype M m).toReal) ≤ B) :
    ∃ m : M, (∑ G : Γ with goodG G ∧ bad m G, (P_G G).toReal) ≤ B := by
  rcases exists_le_sum_pmf_mul (PMF.uniformFintype M)
      (fun m : M ↦ ∑ G : Γ with goodG G ∧ bad m G, (P_G G).toReal) with ⟨m, hm⟩
  refine ⟨m, hm.trans ?_⟩
  simp_rw [Finset.sum_filter, Finset.mul_sum]; rw [Finset.sum_comm]
  calc _ ≤ ∑ G : Γ, (P_G G).toReal * B := Finset.sum_le_sum fun G _ ↦ by
        by_cases hG : goodG G
        · rw [show (∑ m : M, (PMF.uniformFintype M m).toReal *
              if goodG G ∧ bad m G then (P_G G).toReal else 0) =
              (P_G G).toReal * (∑ m : M with bad m G, (PMF.uniformFintype M m).toReal) by
              rw [Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp only [hG, true_and]; split_ifs <;> ring]
          exact mul_le_mul_of_nonneg_left (hbound G hG) ENNReal.toReal_nonneg
        · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hG]]; exact mul_nonneg ENNReal.toReal_nonneg hB
    _ = B := by rw [← Finset.sum_mul, P_G.sum_toReal_eq_one, one_mul]

private lemma prob_exists_mem_le {Row ι : Type*} [Fintype Row] [Nonempty Row]
    {N : ℕ} (U : Finset ι) (S : Finset (Fin N)) (c : ℕ) (hc : c ≤ S.card)
    (P : ι → Fin N → Row → Prop) [∀ v t r, Decidable (P v t r)]
    (hP : ∀ v ∈ U, ∀ t ∈ S, 2 * (Finset.univ.filter (P v t)).card = Fintype.card Row) :
    (∑ M : Fin N → Row with ∃ v ∈ U, ∀ t ∈ S, P v t (M t),
      (PMF.uniformFintype (Fin N → Row) M).toReal) ≤ (U.card : ℝ) / (2 : ℝ) ^ c := by
  calc _ ≤ ∑ v ∈ U, ∑ M : Fin N → Row with ∀ t ∈ S, P v t (M t),
          (PMF.uniformFintype (Fin N → Row) M).toReal := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun M _ ↦ ?_
        split_ifs with hM
        · rcases hM with ⟨v, hv, hMv⟩
          have heq : (if ∀ t ∈ S, P v t (M t) then
              (PMF.uniformFintype (Fin N → Row) M).toReal else 0) =
              (PMF.uniformFintype (Fin N → Row) M).toReal :=
            ite_eq_left_iff.2 fun h ↦ False.elim (h hMv)
          exact heq.symm.le.trans (Finset.single_le_sum
            (f := fun x ↦ if ∀ t ∈ S, P x t (M t) then
              (PMF.uniformFintype (Fin N → Row) M).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hv)
        · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    _ = ∑ _v ∈ U, (1 / (2 : ℝ) ^ S.card) := Finset.sum_congr rfl fun v hv ↦ by
          rw [uniform_prob_filter]; exact prob_pi_forall_mem_eq N S (P v) (hP v hv)
    _ = (U.card : ℝ) / (2 : ℝ) ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (U.card : ℝ) / (2 : ℝ) ^ c :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_right₀ (by norm_num) hc)

private lemma card_erase_zero_vec (a : ℕ) :
    (((Finset.univ : Finset (Fin a → ZMod 2)).erase 0).card : ℝ) = (2 : ℝ) ^ a - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]

private lemma card_erase_zero_prod (a b : ℕ) :
    (((Finset.univ : Finset ((Fin a → ZMod 2) × (Fin b → ZMod 2))).erase 0).card : ℝ) =
      (2 : ℝ) ^ (a + b) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    Nat.cast_sub (Nat.one_le_pow _ 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private lemma two_pow_sub_one_nonneg (a : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ a - 1 := by
  have : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num); linarith

/-- Probabilistic-method existence of a binary linear broadcast matrix $A \in \mathbb{F}_2^{N \times
k}$ whose restrictions to Topology $C$ and Topology $B$ are simultaneously injective with high
probability whenever `countState G topologyC ≥ cC` and `countState G topologyB ≥ cB`. -/
theorem exists_linearBroadcastMatrix (N k cB cC : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ A : Fin N → Fin k → ZMod 2,
      (∑ G : Fin N → ChannelState with
        cB ≤ countState G topologyB ∧ cC ≤ countState G topologyC ∧
        (¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
            fun t : Fin N ↦ if G t = topologyC then matVecMul A u t else 0) ∨
         ¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
            fun t : Fin N ↦ if G t = topologyB then matVecMul A u t else 0)),
        (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤
      ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ cC + ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ cB := by
  have hcol : ∀ (G : Fin N → ChannelState) (g₀ : ChannelState) (c : ℕ), c ≤ countState G g₀ →
      (∑ A : Fin N → Fin k → ZMod 2 with ¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
          fun t : Fin N ↦ if G t = g₀ then matVecMul A u t else 0),
        (PMF.uniformFintype (Fin N → Fin k → ZMod 2) A).toReal) ≤ ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ c :=
    fun G g₀ c hc ↦ by
      let S := Finset.univ.filter fun t : Fin N ↦ G t = g₀
      let U : Finset (Fin k → ZMod 2) := (Finset.univ : Finset (Fin k → ZMod 2)).erase 0
      have hiff : ∀ A : Fin N → Fin k → ZMod 2,
          ¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
            fun t : Fin N ↦ if G t = g₀ then matVecMul A u t else 0) ↔
          ∃ u ∈ U, ∀ t ∈ S, (∑ j : Fin k, A t j * u j) = 0 := fun A ↦ by
        rw [not_injective_iff_exists_ker _ (fun x y ↦ funext fun t ↦ by
          by_cases ht : G t = g₀ <;> simp [ht, matVecMul_def, mul_sub, Finset.sum_sub_distrib])]
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true, S, Finset.mem_filter]
        exact exists_congr fun u ↦ and_congr_right fun _ ↦
          ⟨fun h t ht ↦ by simpa [ht, matVecMul_def] using congrFun h t,
           fun h ↦ funext fun t ↦ by split_ifs with ht <;> simp [matVecMul_def, h, ht]⟩
      have hle := prob_exists_mem_le (Row := Fin k → ZMod 2) U S c hc
        (fun u _ r ↦ (∑ j : Fin k, r j * u j) = 0)
        (fun u hu _ _ ↦ card_dot_eq_const (Finset.mem_erase.1 hu).1 0)
      rw [card_erase_zero_vec k] at hle
      exact (le_of_eq (Finset.sum_congr (by ext A; simp [hiff]) fun _ _ ↦ rfl)).trans hle
  have hB : 0 ≤ ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ cC + ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ cB := by
    have := two_pow_sub_one_nonneg k; positivity
  rcases exists_uniform_bad_le (M := Fin N → Fin k → ZMod 2)
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1))
      (fun G ↦ cB ≤ countState G topologyB ∧ cC ≤ countState G topologyC)
      (fun A G ↦ ¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
          fun t : Fin N ↦ if G t = topologyC then matVecMul A u t else 0) ∨
        ¬ Function.Injective (fun u : Fin k → ZMod 2 ↦
          fun t : Fin N ↦ if G t = topologyB then matVecMul A u t else 0))
      hB (fun G hG ↦ (prob_uniform_or_le _ _).trans
        (add_le_add (hcol G topologyC cC hG.2) (hcol G topologyB cB hG.1))) with ⟨A, hA⟩
  exact ⟨A, (le_of_eq (Finset.sum_congr (by ext G; simp [and_assoc]) fun _ _ ↦ rfl)).trans hA⟩

private lemma matVecMul_sub {N k : ℕ} (A : Fin N → Fin k → ZMod 2) (u v : Fin k → ZMod 2)
    (t : Fin N) : matVecMul A (u - v) t = matVecMul A u t - matVecMul A v t := by
  simp [matVecMul_def, mul_sub, Finset.sum_sub_distrib]

private lemma mac_row_card_left {k₁ ℓ₁ k₂ : ℕ} (u₁ : Fin k₁ → ZMod 2) (s₁ : Fin ℓ₁ → ZMod 2)
    (hne : (u₁, s₁) ≠ 0) (f : (Fin k₂ → ZMod 2) → ZMod 2) :
    2 * (Finset.univ.filter fun r : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2) ↦
      (∑ j, r.1 j * u₁ j) + (∑ j, r.2.1 j * s₁ j) + f r.2.2 = 0).card =
      Fintype.card ((Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2)) := by
  have hor : u₁ ≠ 0 ∨ s₁ ≠ 0 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  rcases hor with hu | hs
  · refine card_prod_half_left (α := Fin k₁ → ZMod 2)
      (β := (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2))
      (fun a b ↦ (∑ j, a j * u₁ j) + (∑ j, b.1 j * s₁ j) + f b.2 = 0) fun b ↦ ?_
    rw [show (Finset.univ.filter fun a : Fin k₁ → ZMod 2 ↦
          (∑ j, a j * u₁ j) + (∑ j, b.1 j * s₁ j) + f b.2 = 0) =
        Finset.univ.filter fun a : Fin k₁ → ZMod 2 ↦
          (∑ j, a j * u₁ j) = -((∑ j, b.1 j * s₁ j) + f b.2) by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_assoc,
          add_eq_zero_iff_eq_neg]]
    exact card_dot_eq_const hu _
  · refine card_prod_half_right (α := Fin k₁ → ZMod 2)
      (β := (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2))
      (fun a b ↦ (∑ j, a j * u₁ j) + (∑ j, b.1 j * s₁ j) + f b.2 = 0) fun a ↦
      card_prod_half_left (α := Fin ℓ₁ → ZMod 2) (β := Fin k₂ → ZMod 2)
        (fun b₁ b₂ ↦ (∑ j, a j * u₁ j) + (∑ j, b₁ j * s₁ j) + f b₂ = 0) fun b₂ ↦ ?_
    rw [show (Finset.univ.filter fun b₁ : Fin ℓ₁ → ZMod 2 ↦
          (∑ j, a j * u₁ j) + (∑ j, b₁ j * s₁ j) + f b₂ = 0) =
        Finset.univ.filter fun b₁ : Fin ℓ₁ → ZMod 2 ↦
          (∑ j, b₁ j * s₁ j) = -((∑ j, a j * u₁ j) + f b₂) by
        ext b₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← add_eq_zero_iff_eq_neg]
        exact iff_of_eq (congrArg (· = 0) (by ring))]
    exact card_dot_eq_const hs _

private lemma mac_row_card_right {k₁ ℓ₁ k₂ : ℕ} (u₂ : Fin k₂ → ZMod 2) (hu : u₂ ≠ 0)
    (f : (Fin k₁ → ZMod 2) → (Fin ℓ₁ → ZMod 2) → ZMod 2) :
    2 * (Finset.univ.filter fun r : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2) ↦
      f r.1 r.2.1 + (∑ j, r.2.2 j * u₂ j) = 0).card =
      Fintype.card ((Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2)) :=
  card_prod_half_right (α := Fin k₁ → ZMod 2) (β := (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2))
    (fun a b ↦ f a b.1 + (∑ j, b.2 j * u₂ j) = 0) fun a ↦
    card_prod_half_right (α := Fin ℓ₁ → ZMod 2) (β := Fin k₂ → ZMod 2)
      (fun b₁ b₂ ↦ f a b₁ + (∑ j, b₂ j * u₂ j) = 0) fun b₁ ↦ by
        rw [show (Finset.univ.filter fun b₂ : Fin k₂ → ZMod 2 ↦
              f a b₁ + (∑ j, b₂ j * u₂ j) = 0) =
            Finset.univ.filter fun b₂ : Fin k₂ → ZMod 2 ↦ (∑ j, b₂ j * u₂ j) = -(f a b₁) by
            ext b₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [add_comm, add_eq_zero_iff_eq_neg]]
        exact card_dot_eq_const hu _

private lemma prob_linear_mac_single_le (N k₁ ℓ₁ k₂ c1 c2 c12 : ℕ)
    (g₁ g₂ : Fin N → ZMod 2) (S1 S2 S12 : Finset (Fin N))
    (hc1 : c1 ≤ S1.card) (hc2 : c2 ≤ S2.card) (hc12 : c12 ≤ S12.card)
    (hg1 : ∀ t ∈ S1, g₁ t = 1) (hg2 : ∀ t ∈ S2, g₂ t = 1)
    (hg12 : ∀ t ∈ S12, g₁ t = 1 ∨ g₂ t = 1) :
    let Row := (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2)
    (∑ M : Fin N → Row with ¬ Function.Injective (fun v : Row ↦ fun t : Fin N ↦
        g₁ t * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
        g₂ t * matVecMul (fun s ↦ (M s).2.2) v.2.2 t),
      (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
    ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ c1 + ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ c2 +
    (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ c12 := by
  intro Row; classical
  let U10 := (Finset.univ : Finset ((Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2))).erase 0
  let U01 := (Finset.univ : Finset (Fin k₂ → ZMod 2)).erase 0
  let U11 := U10 ×ˢ U01
  let P1 : ((Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2)) → Fin N → Row → Prop :=
    fun v _ r ↦ (∑ j, r.1 j * v.1 j) + (∑ j, r.2.1 j * v.2 j) = 0
  let P2 : (Fin k₂ → ZMod 2) → Fin N → Row → Prop := fun u₂ _ r ↦ (∑ j, r.2.2 j * u₂ j) = 0
  let P3 : (((Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2)) × (Fin k₂ → ZMod 2)) → Fin N → Row → Prop :=
    fun w t r ↦ g₁ t * ((∑ j, r.1 j * w.1.1 j) + (∑ j, r.2.1 j * w.1.2 j)) +
      g₂ t * (∑ j, r.2.2 j * w.2 j) = 0
  obtain ⟨E1, hE1_iff⟩ : ∃ E : (Fin N → Row) → Prop,
      ∀ M, E M ↔ ∃ v ∈ U10, ∀ t ∈ S1, P1 v t (M t) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨E2, hE2_iff⟩ : ∃ E : (Fin N → Row) → Prop,
      ∀ M, E M ↔ ∃ u₂ ∈ U01, ∀ t ∈ S2, P2 u₂ t (M t) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨E3, hE3_iff⟩ : ∃ E : (Fin N → Row) → Prop,
      ∀ M, E M ↔ ∃ w ∈ U11, ∀ t ∈ S12, P3 w t (M t) := ⟨_, fun _ ↦ Iff.rfl⟩
  have hsub : (∑ M : Fin N → Row with ¬ Function.Injective (fun v : Row ↦ fun t : Fin N ↦
        g₁ t * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
        g₂ t * matVecMul (fun s ↦ (M s).2.2) v.2.2 t),
      (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      (∑ M : Fin N → Row with E1 M ∨ E2 M ∨ E3 M, (PMF.uniformFintype (Fin N → Row) M).toReal) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ?_⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    have hni := (Finset.mem_filter.1 hM).2
    rw [not_injective_iff_exists_ker _ (fun x y ↦ funext fun t ↦ by
      change g₁ t * (matVecMul (fun s ↦ (M s).1) (x.1 - y.1) t +
          matVecMul (fun s ↦ (M s).2.1) (x.2.1 - y.2.1) t) +
        g₂ t * matVecMul (fun s ↦ (M s).2.2) (x.2.2 - y.2.2) t = _
      rw [matVecMul_sub, matVecMul_sub, matVecMul_sub, Pi.sub_apply]; ring)] at hni
    rcases hni with ⟨⟨u₁, s₁, u₂⟩, hvne, hv0⟩
    by_cases hu2 : u₂ = 0
    · left; rw [hE1_iff]
      have h10 : (u₁, s₁) ≠ 0 := fun h ↦ hvne (by
        rcases Prod.ext_iff.1 h with ⟨rfl, rfl⟩; subst hu2; rfl)
      exact ⟨(u₁, s₁), Finset.mem_erase.2 ⟨h10, Finset.mem_univ _⟩, fun t ht ↦ by
        simpa [P1, hu2, hg1 t ht, matVecMul_def] using congrFun hv0 t⟩
    · by_cases h10 : (u₁, s₁) = 0
      · right; left; rw [hE2_iff]; rcases Prod.ext_iff.1 h10 with ⟨rfl, rfl⟩
        exact ⟨u₂, Finset.mem_erase.2 ⟨hu2, Finset.mem_univ _⟩, fun t ht ↦ by
          simpa [P2, hg2 t ht, matVecMul_def] using congrFun hv0 t⟩
      · right; right; rw [hE3_iff]
        exact ⟨((u₁, s₁), u₂), Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨h10, Finset.mem_univ _⟩,
          Finset.mem_erase.2 ⟨hu2, Finset.mem_univ _⟩⟩, fun t _ ↦ by
          simpa [P3, matVecMul_def] using congrFun hv0 t⟩
  have hE1 : (∑ M : Fin N → Row with E1 M, (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ c1 := by
    have h := prob_exists_mem_le (Row := Row) U10 S1 c1 hc1 P1 fun v hv _ _ ↦ by
      simpa only [P1, add_zero] using
        mac_row_card_left v.1 v.2 (Finset.mem_erase.1 hv).1 (fun _ ↦ 0)
    rw [card_erase_zero_prod k₁ ℓ₁] at h
    exact (le_of_eq (Finset.sum_congr (by ext M; simp [hE1_iff]) fun _ _ ↦ rfl)).trans h
  have hE2 : (∑ M : Fin N → Row with E2 M, (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ c2 := by
    have h := prob_exists_mem_le (Row := Row) U01 S2 c2 hc2 P2 fun u₂ hu _ _ ↦ by
      simpa only [P2, zero_add] using
        mac_row_card_right u₂ (Finset.mem_erase.1 hu).1 (fun _ _ ↦ 0)
    rw [card_erase_zero_vec k₂] at h
    exact (le_of_eq (Finset.sum_congr (by ext M; simp [hE2_iff]) fun _ _ ↦ rfl)).trans h
  have hE3 : (∑ M : Fin N → Row with E3 M, (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ c12 := by
    have h := prob_exists_mem_le (Row := Row) U11 S12 c12 hc12 P3 fun w hw t ht ↦ by
      rcases Finset.mem_product.1 hw with ⟨hw1, hw2⟩
      rcases hg12 t ht with h1 | h2
      · simp only [P3, h1, one_mul]
        exact mac_row_card_left w.1.1 w.1.2 (Finset.mem_erase.1 hw1).1
          (fun r22 ↦ g₂ t * ∑ j, r22 j * w.2 j)
      · simp only [P3, h2, one_mul]
        exact mac_row_card_right w.2 (Finset.mem_erase.1 hw2).1
          (fun r1 r21 ↦ g₁ t * ((∑ j, r1 j * w.1.1 j) + (∑ j, r21 j * w.1.2 j)))
    rw [Finset.card_product, Nat.cast_mul, card_erase_zero_prod, card_erase_zero_vec] at h
    exact (le_of_eq (Finset.sum_congr (by ext M; simp [hE3_iff]) fun _ _ ↦ rfl)).trans h
  have h123 := (prob_uniform_or_le E1 (fun M ↦ E2 M ∨ E3 M)).trans
    (add_le_add le_rfl (prob_uniform_or_le E2 E3))
  exact (hsub.trans h123).trans
    ((add_le_add hE1 (add_le_add hE2 hE3)).trans_eq (add_assoc _ _ _).symm)

/-- Probabilistic-method existence of four linear $\mathbb{F}_2$ encoding matrices
`(A₁, B₁, A₂, B₂)` making both multiple-access maps with side information simultaneously injective
with high probability whenever the topology counts exceed `cAC`, `cAB`, `cABC`. -/
theorem exists_linearMACWithSideInfo (N k₁ k₂ ℓ₁ ℓ₂ cAC cAB cABC : ℕ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ (A₁ : Fin N → Fin k₁ → ZMod 2) (B₁ : Fin N → Fin ℓ₁ → ZMod 2)
      (A₂ : Fin N → Fin k₂ → ZMod 2) (B₂ : Fin N → Fin ℓ₂ → ZMod 2),
      (∑ G : Fin N → ChannelState with
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧
        (¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2) ↦
            fun t : Fin N ↦
              G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2.1 t) +
              G t 0 1 * matVecMul A₂ v.2.2 t) ∨
         ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦
            fun t : Fin N ↦
              G t 1 0 * matVecMul A₁ v.1 t +
              G t 1 1 * (matVecMul A₂ v.2.1 t + matVecMul B₂ v.2.2 t))),
        (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤
      ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC +
      ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ cAB +
      (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ cABC +
      ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB +
      ((2 : ℝ) ^ (k₂ + ℓ₂) - 1) / (2 : ℝ) ^ cAC +
      (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ (k₂ + ℓ₂) - 1)) / (2 : ℝ) ^ cABC := by
  let Mat4 := (Fin N → Fin k₁ → ZMod 2) × (Fin N → Fin ℓ₁ → ZMod 2) ×
    (Fin N → Fin k₂ → ZMod 2) × (Fin N → Fin ℓ₂ → ZMod 2)
  let RHS : ℝ := ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ cAB +
    (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ cABC +
    ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB + ((2 : ℝ) ^ (k₂ + ℓ₂) - 1) / (2 : ℝ) ^ cAC +
    (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ (k₂ + ℓ₂) - 1)) / (2 : ℝ) ^ cABC
  have hRHS_nn : 0 ≤ RHS := by
    have h1 := two_pow_sub_one_nonneg (k₁ + ℓ₁); have h2 := two_pow_sub_one_nonneg k₂
    have h3 := two_pow_sub_one_nonneg k₁; have h4 := two_pow_sub_one_nonneg (k₂ + ℓ₂)
    dsimp only [RHS]; positivity
  let e1 : Mat4 ≃ (Fin N → (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2)) ×
      (Fin N → Fin ℓ₂ → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.1 t, M.2.1 t, M.2.2.1 t), M.2.2.2)
      invFun := fun p ↦ (fun t ↦ (p.1 t).1, fun t ↦ (p.1 t).2.1, fun t ↦ (p.1 t).2.2, p.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e2 : Mat4 ≃ (Fin N → (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) × (Fin k₁ → ZMod 2)) ×
      (Fin N → Fin ℓ₁ → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.2.2.1 t, M.2.2.2 t, M.1 t), M.2.1)
      invFun := fun p ↦ (fun t ↦ (p.1 t).2.2, p.2, fun t ↦ (p.1 t).1, fun t ↦ (p.1 t).2.1)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let ev : (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) × (Fin k₁ → ZMod 2) ≃
      (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) :=
    { toFun := fun v ↦ (v.2.2, v.1, v.2.1), invFun := fun v ↦ (v.2.1, v.2.2, v.1)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let bad1 : Mat4 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2) ↦
      fun t : Fin N ↦ G t 0 0 * (matVecMul M.1 v.1 t + matVecMul M.2.1 v.2.1 t) +
        G t 0 1 * matVecMul M.2.2.1 v.2.2 t)
  let bad2 : Mat4 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦
      fun t : Fin N ↦ G t 1 0 * matVecMul M.1 v.1 t +
        G t 1 1 * (matVecMul M.2.2.1 v.2.1 t + matVecMul M.2.2.2 v.2.2 t))
  have hbound : ∀ G : Fin N → ChannelState,
      (cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC) →
      (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal) ≤ RHS := by
    rintro G ⟨hcAC, hcAB, hcABC⟩
    let SA := Finset.univ.filter fun t : Fin N ↦ G t = topologyA
    let SB := Finset.univ.filter fun t : Fin N ↦ G t = topologyB
    let SC := Finset.univ.filter fun t : Fin N ↦ G t = topologyC
    have hAB : Disjoint SA SB := Finset.disjoint_filter.2 fun _ _ hA hB ↦
      topologyA_ne_topologyB (hA.symm.trans hB)
    have hAC : Disjoint SA SC := Finset.disjoint_filter.2 fun _ _ hA hC ↦
      topologyA_ne_topologyC (hA.symm.trans hC)
    have hBC : Disjoint SB SC := Finset.disjoint_filter.2 fun _ _ hB hC ↦
      topologyB_ne_topologyC (hB.symm.trans hC)
    have hSAC : cAC ≤ (SA ∪ SC).card := by rw [Finset.card_union_of_disjoint hAC]; exact hcAC
    have hSAB : cAB ≤ (SA ∪ SB).card := by rw [Finset.card_union_of_disjoint hAB]; exact hcAB
    have hSABC : cABC ≤ (SA ∪ SB ∪ SC).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB]; exact hcABC
    have hdir : ∀ i : Fin 2, ∀ t ∈ SA ∪ SC, G t i i = 1 := fun i t ht ↦ by
      rcases Finset.mem_union.1 ht with h | h <;> rw [(Finset.mem_filter.1 h).2] <;> simp
    have hcrs : ∀ i : Fin 2, ∀ t ∈ SA ∪ SB, G t i (otherUser i) = 1 := fun i t ht ↦ by
      rcases Finset.mem_union.1 ht with h | h <;> rw [(Finset.mem_filter.1 h).2]
      · simp
      · simp [(otherUser_ne_self i).symm]
    have hact : ∀ i : Fin 2, ∀ t ∈ SA ∪ SB ∪ SC, G t i i = 1 ∨ G t i (otherUser i) = 1 :=
      fun i t ht ↦ by
        rcases Finset.mem_union.1 ht with hAB' | hC
        · rcases Finset.mem_union.1 hAB' with hA | hB
          · left; rw [(Finset.mem_filter.1 hA).2]; simp
          · right; rw [(Finset.mem_filter.1 hB).2]; simp [(otherUser_ne_self i).symm]
        · left; rw [(Finset.mem_filter.1 hC).2]; simp
    have hrx1 : (∑ M : Mat4 with bad1 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
        ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₂ - 1) / (2 : ℝ) ^ cAB +
        (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ k₂ - 1)) / (2 : ℝ) ^ cABC := by
      let Q1 : (Fin N → (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v :
          (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin k₂ → ZMod 2) ↦ fun t : Fin N ↦
            G t 0 0 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
            G t 0 1 * matVecMul (fun s ↦ (M s).2.2) v.2.2 t)
      rw [prob_uniform_of_equiv e1 (fun M ↦ bad1 M G) (fun p ↦ Q1 p.1) (fun _ ↦ Iff.rfl),
        prob_uniform_fst Q1]
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q1]) fun _ _ ↦ rfl)).trans
        (prob_linear_mac_single_le N k₁ ℓ₁ k₂ cAC cAB cABC (fun t ↦ G t 0 0) (fun t ↦ G t 0 1)
          (SA ∪ SC) (SA ∪ SB) (SA ∪ SB ∪ SC) hSAC hSAB hSABC (hdir 0)
          (fun t ht ↦ by simpa [otherUser_zero] using hcrs 0 t ht)
          (fun t ht ↦ by simpa [otherUser_zero] using hact 0 t ht))
    have hrx2 : (∑ M : Mat4 with bad2 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
        ((2 : ℝ) ^ (k₂ + ℓ₂) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB +
        (((2 : ℝ) ^ (k₂ + ℓ₂) - 1) * ((2 : ℝ) ^ k₁ - 1)) / (2 : ℝ) ^ cABC := by
      let Q2 : (Fin N → (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) × (Fin k₁ → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v :
          (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) × (Fin k₁ → ZMod 2) ↦ fun t : Fin N ↦
            G t 1 1 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
            G t 1 0 * matVecMul (fun s ↦ (M s).2.2) v.2.2 t)
      have heq2 : ∀ M : Mat4, bad2 M G ↔ Q2 (e2 M).1 := fun M ↦ not_congr <| by
        have hcomp : (fun v ↦ fun t : Fin N ↦ G t 1 1 * (matVecMul (fun s ↦ ((e2 M).1 s).1) v.1 t +
              matVecMul (fun s ↦ ((e2 M).1 s).2.1) v.2.1 t) +
            G t 1 0 * matVecMul (fun s ↦ ((e2 M).1 s).2.2) v.2.2 t) =
            (fun v : (Fin k₁ → ZMod 2) × (Fin k₂ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦ fun t : Fin N ↦
              G t 1 0 * matVecMul M.1 v.1 t +
              G t 1 1 * (matVecMul M.2.2.1 v.2.1 t + matVecMul M.2.2.2 v.2.2 t)) ∘ ev :=
          funext fun _ ↦ funext fun _ ↦ add_comm _ _
        rw [hcomp]; exact (ev.injective_comp _).symm
      rw [prob_uniform_of_equiv e2 (fun M ↦ bad2 M G) (fun p ↦ Q2 p.1) heq2, prob_uniform_fst Q2]
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q2]) fun _ _ ↦ rfl)).trans
        (prob_linear_mac_single_le N k₂ ℓ₂ k₁ cAC cAB cABC (fun t ↦ G t 1 1) (fun t ↦ G t 1 0)
          (SA ∪ SC) (SA ∪ SB) (SA ∪ SB ∪ SC) hSAC hSAB hSABC (hdir 1)
          (fun t ht ↦ by simpa [otherUser_one] using hcrs 1 t ht)
          (fun t ht ↦ by simpa [otherUser_one] using hact 1 t ht))
    have hor := prob_uniform_or_le (fun M : Mat4 ↦ bad1 M G) (fun M : Mat4 ↦ bad2 M G)
    have hcomm : (((2 : ℝ) ^ (k₂ + ℓ₂) - 1) * ((2 : ℝ) ^ k₁ - 1)) / (2 : ℝ) ^ cABC =
        (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ (k₂ + ℓ₂) - 1)) / (2 : ℝ) ^ cABC := by ring
    dsimp only [RHS]; linarith
  rcases exists_uniform_bad_le (M := Mat4)
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1))
      (fun G ↦
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC)
      (fun M G ↦ bad1 M G ∨ bad2 M G) hRHS_nn hbound with ⟨⟨A₁, B₁, A₂, B₂⟩, hM⟩
  exact ⟨A₁, B₁, A₂, B₂, (le_of_eq (Finset.sum_congr (by ext G; simp [bad1, bad2, and_assoc])
    fun _ _ ↦ rfl)).trans hM⟩

private def stateFinset {N : ℕ} (G : Fin N → ChannelState) (g₀ : ChannelState) : Finset (Fin N) :=
  Finset.univ.filter fun t : Fin N ↦ G t = g₀

private lemma disjoint_stateFinset {N : ℕ} (G : Fin N → ChannelState) {g₁ g₂ : ChannelState}
    (hne : g₁ ≠ g₂) : Disjoint (stateFinset G g₁) (stateFinset G g₂) :=
  Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma card_stateFinset_AC {N : ℕ} (G : Fin N → ChannelState) :
    (stateFinset G topologyA ∪ stateFinset G topologyC).card =
      countState G topologyA + countState G topologyC := by
  rw [Finset.card_union_of_disjoint (disjoint_stateFinset G topologyA_ne_topologyC)]
  simp only [stateFinset, countState_def]

private lemma card_stateFinset_AB {N : ℕ} (G : Fin N → ChannelState) :
    (stateFinset G topologyA ∪ stateFinset G topologyB).card =
      countState G topologyA + countState G topologyB := by
  rw [Finset.card_union_of_disjoint (disjoint_stateFinset G topologyA_ne_topologyB)]
  simp only [stateFinset, countState_def]

private lemma card_stateFinset_ABC {N : ℕ} (G : Fin N → ChannelState) :
    (stateFinset G topologyA ∪ stateFinset G topologyB ∪ stateFinset G topologyC).card =
      countState G topologyA + countState G topologyB + countState G topologyC := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2
      ⟨disjoint_stateFinset G topologyA_ne_topologyC,
        disjoint_stateFinset G topologyB_ne_topologyC⟩),
    Finset.card_union_of_disjoint (disjoint_stateFinset G topologyA_ne_topologyB)]
  simp only [stateFinset, countState_def]

private lemma stateFinset_AC_eq_one {N : ℕ} (G : Fin N → ChannelState) (i : Fin 2)
    {t : Fin N} (ht : t ∈ stateFinset G topologyA ∪ stateFinset G topologyC) : G t i i = 1 := by
  rcases Finset.mem_union.1 ht with h | h <;>
    rw [(Finset.mem_filter.1 h).2] <;> simp

private lemma stateFinset_AB_eq_one {N : ℕ} (G : Fin N → ChannelState) (i : Fin 2)
    {t : Fin N} (ht : t ∈ stateFinset G topologyA ∪ stateFinset G topologyB) :
    G t i (otherUser i) = 1 := by
  rcases Finset.mem_union.1 ht with h | h <;> rw [(Finset.mem_filter.1 h).2]
  · simp
  · simp [(otherUser_ne_self i).symm]

private lemma stateFinset_ABC_eq_one {N : ℕ} (G : Fin N → ChannelState) (i : Fin 2)
    {t : Fin N} (ht : t ∈ stateFinset G topologyA ∪ stateFinset G topologyB ∪
      stateFinset G topologyC) :
    G t i i = 1 ∨ G t i (otherUser i) = 1 := by
  rcases Finset.mem_union.1 ht with hAB | hC
  · rcases Finset.mem_union.1 hAB with hA | hB
    · left; rw [(Finset.mem_filter.1 hA).2]; simp
    · right; rw [(Finset.mem_filter.1 hB).2]; simp [(otherUser_ne_self i).symm]
  · left; rw [(Finset.mem_filter.1 hC).2]; simp

/-- Probabilistic-method existence of three linear $\mathbb{F}_2$ encoding matrices
`(A₁, B₁, A₂)` making both superposition-coding receiver maps simultaneously injective with high
probability whenever the topology counts exceed `cAC`, `cAB`, `cABC`. -/
theorem exists_linearSuperpositionCode (N k₁ ℓ₁ ℓ₂ cAC cAB cABC : ℕ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ (A₁ : Fin N → Fin k₁ → ZMod 2) (B₁ : Fin N → Fin ℓ₁ → ZMod 2)
      (A₂ : Fin N → Fin ℓ₂ → ZMod 2),
      (∑ G : Fin N → ChannelState with
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧
        (¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) ↦
            fun t : Fin N ↦ G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t)) ∨
         ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦
            fun t : Fin N ↦ G t 1 0 * matVecMul A₁ v.1 t + G t 1 1 * matVecMul A₂ v.2 t)),
        (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤
      ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC +
      ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB +
      ((2 : ℝ) ^ ℓ₂ - 1) / (2 : ℝ) ^ cAC +
      (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ ℓ₂ - 1)) / (2 : ℝ) ^ cABC := by
  let Mat3 := (Fin N → Fin k₁ → ZMod 2) × (Fin N → Fin ℓ₁ → ZMod 2) ×
    (Fin N → Fin ℓ₂ → ZMod 2)
  let RHS : ℝ := ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB +
    ((2 : ℝ) ^ ℓ₂ - 1) / (2 : ℝ) ^ cAC +
    (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ ℓ₂ - 1)) / (2 : ℝ) ^ cABC
  have hRHS_nn : 0 ≤ RHS := by
    have h1 := two_pow_sub_one_nonneg (k₁ + ℓ₁); have h2 := two_pow_sub_one_nonneg k₁
    have h3 := two_pow_sub_one_nonneg ℓ₂
    dsimp only [RHS]; positivity
  let e1 : Mat3 ≃ (Fin N → (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin 0 → ZMod 2)) ×
      (Fin N → Fin ℓ₂ → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.1 t, M.2.1 t, Fin.elim0), M.2.2)
      invFun := fun p ↦ (fun t ↦ (p.1 t).1, fun t ↦ (p.1 t).2.1, p.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨f, A2⟩ ↦ Prod.ext (funext fun t ↦
        Prod.ext rfl (Prod.ext rfl (funext fun x ↦ Fin.elim0 x))) rfl }
  let ev1 : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin 0 → ZMod 2) ≃
      (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) :=
    { toFun := fun v ↦ (v.1, v.2.1)
      invFun := fun v ↦ (v.1, v.2, Fin.elim0)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun x ↦ Fin.elim0 x))
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e2 : Mat3 ≃ (Fin N → (Fin ℓ₂ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₁ → ZMod 2)) ×
      (Fin N → Fin ℓ₁ → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.2.2 t, Fin.elim0, M.1 t), M.2.1)
      invFun := fun p ↦ (fun t ↦ (p.1 t).2.2, p.2, fun t ↦ (p.1 t).1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨f, B1⟩ ↦ Prod.ext (funext fun t ↦
        Prod.ext rfl (Prod.ext (funext fun x ↦ Fin.elim0 x) rfl)) rfl }
  let ev2 : (Fin ℓ₂ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₁ → ZMod 2) ≃
      (Fin k₁ → ZMod 2) × (Fin ℓ₂ → ZMod 2) :=
    { toFun := fun v ↦ (v.2.2, v.1)
      invFun := fun v ↦ (v.2, Fin.elim0, v.1)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (funext fun x ↦ Fin.elim0 x) rfl)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let bad1 : Mat3 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) ↦
      fun t : Fin N ↦ G t 0 0 * (matVecMul M.1 v.1 t + matVecMul M.2.1 v.2 t))
  let bad2 : Mat3 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦
      fun t : Fin N ↦ G t 1 0 * matVecMul M.1 v.1 t + G t 1 1 * matVecMul M.2.2 v.2 t)
  have hbound : ∀ G : Fin N → ChannelState,
      (cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC) →
      (∑ M : Mat3 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat3 M).toReal) ≤ RHS := by
    rintro G ⟨hcAC, hcAB, hcABC⟩
    let SAC := stateFinset G topologyA ∪ stateFinset G topologyC
    let SAB := stateFinset G topologyA ∪ stateFinset G topologyB
    let SABC := stateFinset G topologyA ∪ stateFinset G topologyB ∪ stateFinset G topologyC
    have hSAC : cAC ≤ SAC.card := (card_stateFinset_AC G).symm ▸ hcAC
    have hSAB : cAB ≤ SAB.card := (card_stateFinset_AB G).symm ▸ hcAB
    have hSABC : cABC ≤ SABC.card := (card_stateFinset_ABC G).symm ▸ hcABC
    have hrx1 : (∑ M : Mat3 with bad1 M G, (PMF.uniformFintype Mat3 M).toReal) ≤
        ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC := by
      let Q1 : (Fin N → (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin 0 → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v :
          (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin 0 → ZMod 2) ↦ fun t : Fin N ↦
            G t 0 0 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
            G t 0 1 * matVecMul (fun s ↦ (M s).2.2) v.2.2 t)
      have heq1 : ∀ M : Mat3, bad1 M G ↔ Q1 (e1 M).1 := fun M ↦ not_congr <| by
        have hcomp : (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) × (Fin 0 → ZMod 2) ↦
              fun t : Fin N ↦
                G t 0 0 * (matVecMul (fun s ↦ ((e1 M).1 s).1) v.1 t +
                  matVecMul (fun s ↦ ((e1 M).1 s).2.1) v.2.1 t) +
                G t 0 1 * matVecMul (fun s ↦ ((e1 M).1 s).2.2) v.2.2 t) =
            (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₁ → ZMod 2) ↦ fun t : Fin N ↦
              G t 0 0 * (matVecMul M.1 v.1 t + matVecMul M.2.1 v.2 t)) ∘ ev1 :=
          funext fun v ↦ funext fun t ↦ by
            have hz : matVecMul (fun _ : Fin N ↦ (Fin.elim0 : Fin 0 → ZMod 2)) v.2.2 t = 0 := by
              simp [matVecMul_def]
            simp [e1, ev1, hz]
        rw [hcomp]; exact (ev1.injective_comp _).symm
      rw [prob_uniform_of_equiv e1 (fun M ↦ bad1 M G) (fun p ↦ Q1 p.1) heq1,
        prob_uniform_fst Q1]
      have hmac := prob_linear_mac_single_le N k₁ ℓ₁ 0 cAC cAB cABC
        (fun t ↦ G t 0 0) (fun t ↦ G t 0 1) SAC SAB SABC
        hSAC hSAB hSABC (fun _ ht ↦ stateFinset_AC_eq_one G 0 ht)
        (fun _ ht ↦ by simpa [otherUser_zero] using stateFinset_AB_eq_one G 0 ht)
        (fun _ ht ↦ by simpa [otherUser_zero] using stateFinset_ABC_eq_one G 0 ht)
      have hsimp : ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ 0 - 1) / (2 : ℝ) ^ cAB +
          (((2 : ℝ) ^ (k₁ + ℓ₁) - 1) * ((2 : ℝ) ^ 0 - 1)) / (2 : ℝ) ^ cABC =
          ((2 : ℝ) ^ (k₁ + ℓ₁) - 1) / (2 : ℝ) ^ cAC := by ring
      rw [hsimp] at hmac
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q1]) fun _ _ ↦ rfl)).trans hmac
    have hrx2 : (∑ M : Mat3 with bad2 M G, (PMF.uniformFintype Mat3 M).toReal) ≤
        ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB + ((2 : ℝ) ^ ℓ₂ - 1) / (2 : ℝ) ^ cAC +
        (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ ℓ₂ - 1)) / (2 : ℝ) ^ cABC := by
      let Q2 : (Fin N → (Fin ℓ₂ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₁ → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v :
          (Fin ℓ₂ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₁ → ZMod 2) ↦ fun t : Fin N ↦
            G t 1 1 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2.1 t) +
            G t 1 0 * matVecMul (fun s ↦ (M s).2.2) v.2.2 t)
      have heq2 : ∀ M : Mat3, bad2 M G ↔ Q2 (e2 M).1 := fun M ↦ not_congr <| by
        have hcomp : (fun v : (Fin ℓ₂ → ZMod 2) × (Fin 0 → ZMod 2) × (Fin k₁ → ZMod 2) ↦
              fun t : Fin N ↦
                G t 1 1 * (matVecMul (fun s ↦ ((e2 M).1 s).1) v.1 t +
                  matVecMul (fun s ↦ ((e2 M).1 s).2.1) v.2.1 t) +
                G t 1 0 * matVecMul (fun s ↦ ((e2 M).1 s).2.2) v.2.2 t) =
            (fun v : (Fin k₁ → ZMod 2) × (Fin ℓ₂ → ZMod 2) ↦ fun t : Fin N ↦
              G t 1 0 * matVecMul M.1 v.1 t + G t 1 1 * matVecMul M.2.2 v.2 t) ∘ ev2 :=
          funext fun v ↦ funext fun t ↦ by
            have hz : matVecMul (fun _ : Fin N ↦ (Fin.elim0 : Fin 0 → ZMod 2)) v.2.1 t = 0 := by
              simp [matVecMul_def]
            simp [e2, ev2, hz, add_comm]
        rw [hcomp]; exact (ev2.injective_comp _).symm
      rw [prob_uniform_of_equiv e2 (fun M ↦ bad2 M G) (fun p ↦ Q2 p.1) heq2,
        prob_uniform_fst Q2]
      have hmac := prob_linear_mac_single_le N ℓ₂ 0 k₁ cAC cAB cABC
        (fun t ↦ G t 1 1) (fun t ↦ G t 1 0) SAC SAB SABC
        hSAC hSAB hSABC (fun _ ht ↦ stateFinset_AC_eq_one G 1 ht)
        (fun _ ht ↦ by simpa [otherUser_one] using stateFinset_AB_eq_one G 1 ht)
        (fun _ ht ↦ by simpa [otherUser_one] using stateFinset_ABC_eq_one G 1 ht)
      have hsimp : ((2 : ℝ) ^ (ℓ₂ + 0) - 1) / (2 : ℝ) ^ cAC + ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB +
          (((2 : ℝ) ^ (ℓ₂ + 0) - 1) * ((2 : ℝ) ^ k₁ - 1)) / (2 : ℝ) ^ cABC =
          ((2 : ℝ) ^ k₁ - 1) / (2 : ℝ) ^ cAB + ((2 : ℝ) ^ ℓ₂ - 1) / (2 : ℝ) ^ cAC +
          (((2 : ℝ) ^ k₁ - 1) * ((2 : ℝ) ^ ℓ₂ - 1)) / (2 : ℝ) ^ cABC := by
        rw [add_zero]; ring
      rw [hsimp] at hmac
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q2]) fun _ _ ↦ rfl)).trans hmac
    have hor := prob_uniform_or_le (fun M : Mat3 ↦ bad1 M G) (fun M : Mat3 ↦ bad2 M G)
    dsimp only [RHS]; linarith
  rcases exists_uniform_bad_le (M := Mat3)
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1))
      (fun G ↦
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC)
      (fun M G ↦ bad1 M G ∨ bad2 M G) hRHS_nn hbound with ⟨⟨A₁, B₁, A₂⟩, hM⟩
  exact ⟨A₁, B₁, A₂, (le_of_eq (Finset.sum_congr (by ext G; simp [bad1, bad2, and_assoc])
    fun _ _ ↦ rfl)).trans hM⟩

private lemma prob_linear_nocache_mac_single_le (N kB kA c1 c12 : ℕ)
    (g₁ g₂ : Fin N → ZMod 2) (S1 S12 : Finset (Fin N))
    (hc1 : c1 ≤ S1.card) (hc12 : c12 ≤ S12.card)
    (hg1 : ∀ t ∈ S1, g₁ t = 1)
    (hg12 : ∀ t ∈ S12, g₁ t = 1 ∨ g₂ t = 1) :
    let Row := (Fin kB → ZMod 2) × (Fin kA → ZMod 2) × (Fin kA → ZMod 2)
    (∑ M : Fin N → Row with ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
        fun t : Fin N ↦
          g₁ t * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2 t) +
          g₂ t * matVecMul (fun s ↦ (M s).2.2) (-v.2) t),
      (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
    ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ c1 +
    (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ c12 := by
  intro Row; classical
  let U1 : Finset (Fin kB → ZMod 2) := (Finset.univ : Finset (Fin kB → ZMod 2)).erase 0
  let U2 : Finset ((Fin kB → ZMod 2) × (Fin kA → ZMod 2)) :=
    Finset.univ ×ˢ (Finset.univ : Finset (Fin kA → ZMod 2)).erase 0
  let P1 : (Fin kB → ZMod 2) → Fin N → Row → Prop :=
    fun b _ r ↦ (∑ j, r.1 j * b j) = 0
  let P2 : ((Fin kB → ZMod 2) × (Fin kA → ZMod 2)) → Fin N → Row → Prop :=
    fun v t r ↦ g₁ t * ((∑ j, r.1 j * v.1 j) + (∑ j, r.2.1 j * v.2 j)) +
      g₂ t * (∑ j, r.2.2 j * (-v.2) j) = 0
  obtain ⟨E1, hE1_iff⟩ : ∃ E : (Fin N → Row) → Prop,
      ∀ M, E M ↔ ∃ b ∈ U1, ∀ t ∈ S1, P1 b t (M t) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨E2, hE2_iff⟩ : ∃ E : (Fin N → Row) → Prop,
      ∀ M, E M ↔ ∃ v ∈ U2, ∀ t ∈ S12, P2 v t (M t) := ⟨_, fun _ ↦ Iff.rfl⟩
  have hsub : (∑ M : Fin N → Row with ¬ Function.Injective
        (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦ fun t : Fin N ↦
          g₁ t * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2 t) +
          g₂ t * matVecMul (fun s ↦ (M s).2.2) (-v.2) t),
      (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      (∑ M : Fin N → Row with E1 M ∨ E2 M, (PMF.uniformFintype (Fin N → Row) M).toReal) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun M hM ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ?_⟩) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
    have hni := (Finset.mem_filter.1 hM).2
    rw [not_injective_iff_exists_ker _ (fun x y ↦ funext fun t ↦ by
      change g₁ t * (matVecMul (fun s ↦ (M s).1) (x.1 - y.1) t +
          matVecMul (fun s ↦ (M s).2.1) (x.2 - y.2) t) +
        g₂ t * matVecMul (fun s ↦ (M s).2.2) (-(x.2 - y.2)) t = _
      rw [neg_sub', matVecMul_sub, matVecMul_sub, matVecMul_sub, Pi.sub_apply]; ring)] at hni
    rcases hni with ⟨⟨b, a⟩, hvne, hv0⟩
    by_cases ha : a = 0
    · left; rw [hE1_iff]
      have hb : b ≠ 0 := fun h ↦ hvne (Prod.ext h ha)
      exact ⟨b, Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩, fun t ht ↦ by
        simpa [P1, ha, hg1 t ht, matVecMul_def] using congrFun hv0 t⟩
    · right; rw [hE2_iff]
      exact ⟨(b, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩⟩, fun t _ ↦ by
        simpa [P2, matVecMul_def] using congrFun hv0 t⟩
  have hE1 : (∑ M : Fin N → Row with E1 M, (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ c1 := by
    have h := prob_exists_mem_le (Row := Row) U1 S1 c1 hc1 P1 fun b hb _ _ ↦
      card_prod_half_left (α := Fin kB → ZMod 2)
        (β := (Fin kA → ZMod 2) × (Fin kA → ZMod 2))
        (fun r1 _ ↦ (∑ j, r1 j * b j) = 0)
        (fun _ ↦ card_dot_eq_const (Finset.mem_erase.1 hb).1 0)
    rw [card_erase_zero_vec kB] at h
    exact (le_of_eq (Finset.sum_congr (by ext M; simp [hE1_iff]) fun _ _ ↦ rfl)).trans h
  have hE2 : (∑ M : Fin N → Row with E2 M, (PMF.uniformFintype (Fin N → Row) M).toReal) ≤
      (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ c12 := by
    have h := prob_exists_mem_le (Row := Row) U2 S12 c12 hc12 P2 fun v hv t ht ↦ by
      have ha : v.2 ≠ 0 := (Finset.mem_erase.1 (Finset.mem_product.1 hv).2).1
      rcases hg12 t ht with h1 | h2
      · simp only [P2, h1, one_mul]
        exact mac_row_card_left v.1 v.2 (fun h ↦ ha (congrArg Prod.snd h))
          (fun r22 ↦ g₂ t * ∑ j, r22 j * (-v.2) j)
      · simp only [P2, h2, one_mul]
        exact mac_row_card_right (-v.2) (neg_ne_zero.2 ha)
          (fun r1 r21 ↦ g₁ t * ((∑ j, r1 j * v.1 j) + (∑ j, r21 j * v.2 j)))
    have hcardU2 : (U2.card : ℝ) = (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, card_erase_zero_vec kA]
    rw [hcardU2] at h
    exact (le_of_eq (Finset.sum_congr (by ext M; simp [hE2_iff]) fun _ _ ↦ rfl)).trans h
  exact (hsub.trans (prob_uniform_or_le E1 E2)).trans (add_le_add hE1 hE2)

private def swapBCState (g : ChannelState) : ChannelState := fun i j ↦ g i (otherUser j)

private lemma swapBCState_involutive : Function.Involutive swapBCState := fun g ↦ by
  funext i j; simp [swapBCState]

private lemma swapBCState_topologyA : swapBCState topologyA = topologyA := by
  funext i j; simp [swapBCState]

private lemma swapBCState_topologyB : swapBCState topologyB = topologyC := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [swapBCState]

private lemma swapBCState_topologyC : swapBCState topologyC = topologyB := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [swapBCState]

private lemma swapBCState_topologyD : swapBCState topologyD = topologyD := by
  funext i j; simp [swapBCState]

private lemma fourTopologyPMF_swapBCState (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (g : ChannelState) :
    fourTopologyPMF δ hδ0 hδ1 (swapBCState g) = fourTopologyPMF δ hδ0 hδ1 g := by
  have hiff : ∀ t₁ t₂ : ChannelState, swapBCState t₁ = t₂ → (swapBCState g = t₂ ↔ g = t₁) :=
    fun t₁ t₂ ht ↦ ⟨fun h ↦ by
      have h' := congrArg swapBCState h
      rw [swapBCState_involutive g, ← ht, swapBCState_involutive t₁] at h'
      exact h', fun h ↦ by rw [h, ht]⟩
  simp only [fourTopologyPMF_apply, fourTopologyMass_def,
    hiff topologyA topologyA swapBCState_topologyA,
    hiff topologyC topologyB swapBCState_topologyC,
    hiff topologyB topologyC swapBCState_topologyB,
    hiff topologyD topologyD swapBCState_topologyD]
  by_cases hA : g = topologyA
  · simp [hA]
  · by_cases hB : g = topologyB
    · simp [hB]
    · by_cases hC : g = topologyC <;> simp [hA, hB, hC]

private lemma countState_swapBCSeq {N : ℕ} (G : Fin N → ChannelState) (t₁ t₂ : ChannelState)
    (ht : swapBCState t₁ = t₂) :
    countState (fun s ↦ swapBCState (G s)) t₂ = countState G t₁ := by
  simp only [countState_def]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by
    have h' := congrArg swapBCState h
    rw [swapBCState_involutive (G s), ← ht, swapBCState_involutive t₁] at h'
    exact h', fun h ↦ by rw [h, ht]⟩

private lemma sum_goodG_two_div_pow_le (N cAC cAB cABC : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let P_G := PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1)
    let goodG : (Fin N → ChannelState) → Prop := fun G ↦
      cAC ≤ countState G topologyA + countState G topologyC ∧
      cAB ≤ countState G topologyA + countState G topologyB ∧
      cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC
    (∑ G : Fin N → ChannelState with goodG G,
      (P_G G).toReal * (2 / (2 : ℝ) ^ (countState G topologyA + countState G topologyC))) ≤
    1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB := by
  intro P_G goodG; classical
  let X : (Fin N → ChannelState) → ℕ := fun G ↦ countState G topologyA + countState G topologyC
  let Y : (Fin N → ChannelState) → ℕ := fun G ↦ countState G topologyA + countState G topologyB
  by_cases hcab : cAB ≤ cAC
  · calc (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal * (2 / (2 : ℝ) ^ X G))
        ≤ ∑ G : Fin N → ChannelState with goodG G,
            (P_G G).toReal * (1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB) := by
          refine Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hcAC : cAC ≤ X G := (Finset.mem_filter.1 hG).2.1
          have hcAB : cAB ≤ X G := hcab.trans hcAC
          have h1 : 1 / (2 : ℝ) ^ X G ≤ 1 / (2 : ℝ) ^ cAC :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcAC)
          have h2 : 1 / (2 : ℝ) ^ X G ≤ 1 / (2 : ℝ) ^ cAB :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcAB)
          rw [show (2 : ℝ) / (2 : ℝ) ^ X G = 1 / (2 : ℝ) ^ X G + 1 / (2 : ℝ) ^ X G by ring]
          exact add_le_add h1 h2
      _ = (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal) *
            (1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal)
              ≤ ∑ G : Fin N → ChannelState, (P_G G).toReal :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
            _ = 1 := P_G.sum_toReal_eq_one
      _ = 1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB := one_mul _
  · push Not at hcab
    let E1 := Finset.univ.filter fun G : Fin N → ChannelState ↦ goodG G ∧ X G < cAB
    let E2 := Finset.univ.filter fun G : Fin N → ChannelState ↦ goodG G ∧ cAB ≤ X G
    let sw : (Fin N → ChannelState) → (Fin N → ChannelState) := fun G t ↦ swapBCState (G t)
    have hsw_inj : Function.Injective sw := fun G₁ G₂ h ↦
      funext fun t ↦ swapBCState_involutive.injective (congrFun h t)
    have hsw_X : ∀ G, X (sw G) = Y G := fun G ↦ by
      simp only [X, Y, sw]
      rw [countState_swapBCSeq G topologyA topologyA swapBCState_topologyA,
        countState_swapBCSeq G topologyB topologyC swapBCState_topologyB]
    have hsw_Y : ∀ G, Y (sw G) = X G := fun G ↦ by
      simp only [X, Y, sw]
      rw [countState_swapBCSeq G topologyA topologyA swapBCState_topologyA,
        countState_swapBCSeq G topologyC topologyB swapBCState_topologyC]
    have hsw_prob : ∀ G, (P_G (sw G)).toReal = (P_G G).toReal := fun G ↦ by
      simp only [P_G, PMF.pi_apply, sw, fourTopologyPMF_swapBCState]
    have hd1 : Disjoint E1 (E1.image sw) := Finset.disjoint_left.2 fun G hG1 hGsw ↦ by
      rcases Finset.mem_image.1 hGsw with ⟨G', hG', rfl⟩
      have h1 : X (sw G') < cAB := (Finset.mem_filter.1 hG1).2.2
      have h2 : cAB ≤ Y G' := (Finset.mem_filter.1 hG').2.1.2.1
      rw [hsw_X] at h1; omega
    have hd2 : Disjoint E1 E2 := Finset.disjoint_left.2 fun G hG1 hG2 ↦
      Nat.not_le.2 (Finset.mem_filter.1 hG1).2.2 (Finset.mem_filter.1 hG2).2.2
    have hd3 : Disjoint (E1.image sw) E2 := Finset.disjoint_left.2 fun G hGsw hG2 ↦ by
      rcases Finset.mem_image.1 hGsw with ⟨G', hG', rfl⟩
      have h1 : X G' < cAB := (Finset.mem_filter.1 hG').2.2
      have h2 : cAB ≤ Y (sw G') := (Finset.mem_filter.1 hG2).2.1.2.1
      rw [hsw_Y] at h2; omega
    let p1 : ℝ := ∑ G ∈ E1, (P_G G).toReal
    let p2 : ℝ := ∑ G ∈ E2, (P_G G).toReal
    have hp1_nn : 0 ≤ p1 := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hp2_nn : 0 ≤ p2 := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hsum_prob : 2 * p1 + p2 ≤ 1 := by
      have himg : (∑ G ∈ E1.image sw, (P_G G).toReal) = p1 := by
        rw [Finset.sum_image (fun G₁ _ G₂ _ h ↦ hsw_inj h)]
        exact Finset.sum_congr rfl fun G _ ↦ hsw_prob G
      calc 2 * p1 + p2
          = p1 + (∑ G ∈ E1.image sw, (P_G G).toReal) + p2 := by rw [himg]; ring
        _ = ∑ G ∈ (E1 ∪ E1.image sw) ∪ E2, (P_G G).toReal := by
            rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd2, hd3⟩),
              Finset.sum_union hd1]
        _ ≤ ∑ G : Fin N → ChannelState, (P_G G).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := P_G.sum_toReal_eq_one
    have hp2_le : p2 ≤ 1 := by linarith
    have hpart : (Finset.univ.filter goodG) = E1 ∪ E2 := by
      ext G; simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hG; rcases lt_or_ge (X G) cAB with hlt | hge
        · exact Or.inl ⟨hG, hlt⟩
        · exact Or.inr ⟨hG, hge⟩
      · rintro (⟨hG, _⟩ | ⟨hG, _⟩) <;> exact hG
    have hE1_sum : (∑ G ∈ E1, (P_G G).toReal * (2 / (2 : ℝ) ^ X G)) ≤
        2 * p1 * (1 / (2 : ℝ) ^ cAC) := by
      calc (∑ G ∈ E1, (P_G G).toReal * (2 / (2 : ℝ) ^ X G))
          ≤ ∑ G ∈ E1, (P_G G).toReal * (2 / (2 : ℝ) ^ cAC) := by
            refine Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hcAC : cAC ≤ X G := (Finset.mem_filter.1 hG).2.1.1
            exact div_le_div_of_nonneg_left zero_le_two (by positivity)
              (pow_le_pow_right₀ (by norm_num) hcAC)
        _ = p1 * (2 / (2 : ℝ) ^ cAC) := (Finset.sum_mul _ _ _).symm
        _ = 2 * p1 * (1 / (2 : ℝ) ^ cAC) := by ring
    have hE2_sum : (∑ G ∈ E2, (P_G G).toReal * (2 / (2 : ℝ) ^ X G)) ≤
        2 * p2 * (1 / (2 : ℝ) ^ cAB) := by
      calc (∑ G ∈ E2, (P_G G).toReal * (2 / (2 : ℝ) ^ X G))
          ≤ ∑ G ∈ E2, (P_G G).toReal * (2 / (2 : ℝ) ^ cAB) := by
            refine Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hcAB : cAB ≤ X G := (Finset.mem_filter.1 hG).2.2
            exact div_le_div_of_nonneg_left zero_le_two (by positivity)
              (pow_le_pow_right₀ (by norm_num) hcAB)
        _ = p2 * (2 / (2 : ℝ) ^ cAB) := (Finset.sum_mul _ _ _).symm
        _ = 2 * p2 * (1 / (2 : ℝ) ^ cAB) := by ring
    let A : ℝ := 1 / (2 : ℝ) ^ cAC
    let B : ℝ := 1 / (2 : ℝ) ^ cAB
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hBA : B ≤ A :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hcab.le)
    rw [hpart, Finset.sum_union hd2]
    calc (∑ G ∈ E1, (P_G G).toReal * (2 / (2 : ℝ) ^ X G)) +
          (∑ G ∈ E2, (P_G G).toReal * (2 / (2 : ℝ) ^ X G))
        ≤ 2 * p1 * A + 2 * p2 * B := add_le_add hE1_sum hE2_sum
      _ = 2 * p1 * A + p2 * B + p2 * B := by ring
      _ ≤ 2 * p1 * A + p2 * A + p2 * B := by gcongr
      _ = (2 * p1 + p2) * A + p2 * B := by ring
      _ ≤ 1 * A + 1 * B :=
          add_le_add (mul_le_mul_of_nonneg_right hsum_prob (hB_nn.trans hBA))
            (mul_le_mul_of_nonneg_right hp2_le hB_nn)
      _ = A + B := by ring

/-- Probabilistic-method existence of four linear $\mathbb{F}_2$ encoding matrices
`(A₁, B₁, A₂, B₂)` for the no-cache multiple-access phase making both receiver decoding maps
simultaneously injective with high probability whenever the topology counts exceed `cAC`, `cAB`,
`cABC`. -/
theorem exists_linearNoCacheMACCode (N kB kA cAC cAB cABC : ℕ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ (A₁ : Fin N → Fin kB → ZMod 2) (B₁ : Fin N → Fin kA → ZMod 2)
      (A₂ : Fin N → Fin kB → ZMod 2) (B₂ : Fin N → Fin kA → ZMod 2),
      (∑ G : Fin N → ChannelState with
        cAC ≤ countState G topologyA + countState G topologyC ∧
        cAB ≤ countState G topologyA + countState G topologyB ∧
        cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC ∧
        (¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
            fun t : Fin N ↦
              G t 0 0 * (matVecMul A₁ v.1 t + matVecMul B₁ v.2 t) +
              G t 0 1 * matVecMul B₂ (-v.2) t) ∨
         ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
            fun t : Fin N ↦
              G t 1 1 * (matVecMul A₂ v.1 t + matVecMul B₂ v.2 t) +
              G t 1 0 * matVecMul B₁ (-v.2) t)),
        (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤
      ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAC +
      (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC +
      ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAB +
      (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC := by
  classical
  let Mat4 := (Fin N → Fin kB → ZMod 2) × (Fin N → Fin kA → ZMod 2) ×
    (Fin N → Fin kB → ZMod 2) × (Fin N → Fin kA → ZMod 2)
  let P_G := PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1)
  let goodG : (Fin N → ChannelState) → Prop := fun G ↦
    cAC ≤ countState G topologyA + countState G topologyC ∧
    cAB ≤ countState G topologyA + countState G topologyB ∧
    cABC ≤ countState G topologyA + countState G topologyB + countState G topologyC
  let bad1 : Mat4 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
      fun t : Fin N ↦
        G t 0 0 * (matVecMul M.1 v.1 t + matVecMul M.2.1 v.2 t) +
        G t 0 1 * matVecMul M.2.2.2 (-v.2) t)
  let bad2 : Mat4 → (Fin N → ChannelState) → Prop := fun M G ↦
    ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
      fun t : Fin N ↦
        G t 1 1 * (matVecMul M.2.2.1 v.1 t + matVecMul M.2.2.2 v.2 t) +
        G t 1 0 * matVecMul M.2.1 (-v.2) t)
  let f : Mat4 → ℝ := fun M ↦
    ∑ G : Fin N → ChannelState with goodG G ∧ (bad1 M G ∨ bad2 M G), (P_G G).toReal
  rcases exists_le_sum_pmf_mul (PMF.uniformFintype Mat4) f with ⟨⟨A₁, B₁, A₂, B₂⟩, hM⟩
  refine ⟨A₁, B₁, A₂, B₂, ?_⟩
  let e1 : Mat4 ≃
      (Fin N → (Fin kB → ZMod 2) × (Fin kA → ZMod 2) × (Fin kA → ZMod 2)) ×
      (Fin N → Fin kB → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.1 t, M.2.1 t, M.2.2.2 t), M.2.2.1)
      invFun := fun p ↦ (fun t ↦ (p.1 t).1, fun t ↦ (p.1 t).2.1, p.2, fun t ↦ (p.1 t).2.2)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e2 : Mat4 ≃
      (Fin N → (Fin kB → ZMod 2) × (Fin kA → ZMod 2) × (Fin kA → ZMod 2)) ×
      (Fin N → Fin kB → ZMod 2) :=
    { toFun := fun M ↦ (fun t ↦ (M.2.2.1 t, M.2.2.2 t, M.2.1 t), M.1)
      invFun := fun p ↦ (p.2, fun t ↦ (p.1 t).2.2, fun t ↦ (p.1 t).1, fun t ↦ (p.1 t).2.1)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hG_prob : ∀ G : Fin N → ChannelState, goodG G →
      (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
      2 * (((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ (countState G topologyA + countState G topologyC)) +
      2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC) := by
    intro G hG
    let SAC := stateFinset G topologyA ∪ stateFinset G topologyC
    let SABC := stateFinset G topologyA ∪ stateFinset G topologyB ∪ stateFinset G topologyC
    have hSAC : countState G topologyA + countState G topologyC ≤ SAC.card :=
      (card_stateFinset_AC G).ge
    have hSABC : cABC ≤ SABC.card := (card_stateFinset_ABC G).symm ▸ hG.2.2
    have hrx1 : (∑ M : Mat4 with bad1 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
        ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ (countState G topologyA + countState G topologyC) +
        (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC := by
      let Q1 : (Fin N → (Fin kB → ZMod 2) × (Fin kA → ZMod 2) × (Fin kA → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
          fun t : Fin N ↦
            G t 0 0 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2 t) +
            G t 0 1 * matVecMul (fun s ↦ (M s).2.2) (-v.2) t)
      rw [prob_uniform_of_equiv e1 (fun M ↦ bad1 M G) (fun p ↦ Q1 p.1) (fun _ ↦ Iff.rfl),
        prob_uniform_fst Q1]
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q1]) fun _ _ ↦ rfl)).trans
        (prob_linear_nocache_mac_single_le N kB kA
          (countState G topologyA + countState G topologyC) cABC
          (fun t ↦ G t 0 0) (fun t ↦ G t 0 1) SAC SABC hSAC hSABC
          (fun _ ht ↦ stateFinset_AC_eq_one G 0 ht)
          (fun _ ht ↦ by simpa [otherUser_zero] using stateFinset_ABC_eq_one G 0 ht))
    have hrx2 : (∑ M : Mat4 with bad2 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
        ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ (countState G topologyA + countState G topologyC) +
        (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC := by
      let Q2 : (Fin N → (Fin kB → ZMod 2) × (Fin kA → ZMod 2) × (Fin kA → ZMod 2)) → Prop :=
        fun M ↦ ¬ Function.Injective (fun v : (Fin kB → ZMod 2) × (Fin kA → ZMod 2) ↦
          fun t : Fin N ↦
            G t 1 1 * (matVecMul (fun s ↦ (M s).1) v.1 t + matVecMul (fun s ↦ (M s).2.1) v.2 t) +
            G t 1 0 * matVecMul (fun s ↦ (M s).2.2) (-v.2) t)
      rw [prob_uniform_of_equiv e2 (fun M ↦ bad2 M G) (fun p ↦ Q2 p.1) (fun _ ↦ Iff.rfl),
        prob_uniform_fst Q2]
      exact (le_of_eq (Finset.sum_congr (by ext M; simp [Q2]) fun _ _ ↦ rfl)).trans
        (prob_linear_nocache_mac_single_le N kB kA
          (countState G topologyA + countState G topologyC) cABC
          (fun t ↦ G t 1 1) (fun t ↦ G t 1 0) SAC SABC hSAC hSABC
          (fun _ ht ↦ stateFinset_AC_eq_one G 1 ht)
          (fun _ ht ↦ by simpa [otherUser_one] using stateFinset_ABC_eq_one G 1 ht))
    exact (prob_uniform_or_le (fun M : Mat4 ↦ bad1 M G) (fun M : Mat4 ↦ bad2 M G)).trans
      (by linarith)
  have hexp : (∑ M : Mat4, (PMF.uniformFintype Mat4 M).toReal * f M) ≤
      ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAC +
      (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC +
      ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAB +
      (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC := by
    have hswap : (∑ M : Mat4, (PMF.uniformFintype Mat4 M).toReal * f M) =
        ∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal *
          (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal) := by
      simp_rw [f, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      by_cases hG : goodG G
      · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hG))]
        exact Finset.sum_congr rfl fun M _ ↦ by
          by_cases hbad : bad1 M G ∨ bad2 M G <;> simp [hG, hbad, mul_comm]
      · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hG h))]
        exact Finset.sum_eq_zero fun M _ ↦ by simp [hG]
    rw [hswap]
    have hsplit : (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal *
          (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal)) ≤
        ((2 : ℝ) ^ kB - 1) * (∑ G : Fin N → ChannelState with goodG G,
          (P_G G).toReal * (2 / (2 : ℝ) ^ (countState G topologyA + countState G topologyC))) +
        (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal) *
          (2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC)) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun G hG ↦ ?_
      have hterm : (P_G G).toReal *
          (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal) ≤
          (P_G G).toReal *
            (2 * (((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ (countState G topologyA +
              countState G topologyC)) +
            2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC)) :=
        mul_le_mul_of_nonneg_left (hG_prob G (Finset.mem_filter.1 hG).2) ENNReal.toReal_nonneg
      exact hterm.trans_eq (by ring)
    have hX := sum_goodG_two_div_pow_le N cAC cAB cABC δ hδ0 hδ1
    have hZ : (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal) ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans
        P_G.sum_toReal_eq_one.le
    have hkB_nn : (0 : ℝ) ≤ (2 : ℝ) ^ kB - 1 := two_pow_sub_one_nonneg kB
    have hkA_nn : (0 : ℝ) ≤ (2 : ℝ) ^ kA - 1 := two_pow_sub_one_nonneg kA
    have hC_nn : (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC) := by
      positivity
    calc (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal *
            (∑ M : Mat4 with bad1 M G ∨ bad2 M G, (PMF.uniformFintype Mat4 M).toReal))
        ≤ ((2 : ℝ) ^ kB - 1) * (∑ G : Fin N → ChannelState with goodG G,
            (P_G G).toReal * (2 / (2 : ℝ) ^ (countState G topologyA + countState G topologyC))) +
          (∑ G : Fin N → ChannelState with goodG G, (P_G G).toReal) *
            (2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC)) := hsplit
      _ ≤ ((2 : ℝ) ^ kB - 1) * (1 / (2 : ℝ) ^ cAC + 1 / (2 : ℝ) ^ cAB) +
          1 * (2 * ((2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX hkB_nn) (mul_le_mul_of_nonneg_right hZ hC_nn)
      _ = ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAC +
          (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC +
          ((2 : ℝ) ^ kB - 1) / (2 : ℝ) ^ cAB +
          (2 : ℝ) ^ kB * ((2 : ℝ) ^ kA - 1) / (2 : ℝ) ^ cABC := by ring
  exact (le_of_eq (Finset.sum_congr (by ext G; simp [goodG, bad1, bad2, and_assoc])
    fun _ _ ↦ rfl)).trans (hM.trans hexp)

end LinearF2Coding

end Papers.arxiv_2104_13556

end
