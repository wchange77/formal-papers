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

public import Papers.arxiv_2207_09707.Automata.ParityGame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-!
# Jurdziński Small Progress Measures for Finite Min-Parity Games

Implements executable Jurdziński Small Progress Measures (`spmTop`, `spmProg`, `spmLift`,
`spmSolve`) encoded as single base-`(n + 1)` natural numbers `≤ (n + 1) ^ (bound / 2)` and proves
exact equivalence with Even's winning region (`spmSolve_lt_top_iff`).

## Main definitions

* `Papers.arxiv_2207_09707.spmTop`: sentinel value `(n + 1) ^ (bound / 2)`.
* `Papers.arxiv_2207_09707.spmProg`: single-step base-`(n + 1)` progress operator.
* `Papers.arxiv_2207_09707.spmLift`: synchronous Jurdziński lift step.
* `Papers.arxiv_2207_09707.spmSolve`: least-fixpoint Small Progress Measures solver.

## Main results

* `Papers.arxiv_2207_09707.spmSolve_sound`: `spmSolve G v < spmTop n G.bound → G.EvenWins v`.
* `Papers.arxiv_2207_09707.spmSolve_complete`: `G.EvenWins v → spmSolve G v < spmTop n G.bound`.
* `Papers.arxiv_2207_09707.spmSolve_lt_top_iff`: exact characterization of Even's winning region.

## References

* M. Jurdziński, *Small Progress Measures for Solving Parity Games*, STACS 2000, LNCS 1770,
  pp. 290–301, 2000.
* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Jurdziński Small Progress Measures as Single Base-`(n + 1)` Natural Numbers -/

/-- Top sentinel value `(n + 1) ^ (bound / 2)` for Small Progress Measures. -/
@[expose] def spmTop (n bound : ℕ) : ℕ :=
  (n + 1) ^ (bound / 2)

/-- Single-step progress operator `prog(p, x)` encoded in base `n + 1`:
truncates coordinates strictly below `p` and bumps the `(p / 2)`-th base-`(n + 1)` digit when `p`
is odd, saturating at `spmTop n bound`. -/
@[expose] def spmProg (n bound p x : ℕ) : ℕ :=
  let B := n + 1
  let h := bound / 2
  let top := B ^ h
  if top ≤ x then top
  else
    let k := (p + 1) / 2
    let stride := B ^ (h - k)
    if p % 2 = 0 then (x / stride) * stride
    else min top ((x / stride + 1) * stride)

/-- Single-pass synchronous Jurdziński lift operator on a measure table `f : Fin n → ℕ`. -/
@[expose] def spmLift {n : ℕ} (G : FinParityGame n) (f : Fin n → ℕ) (v : Fin n) : ℕ :=
  let top := spmTop n G.bound
  if G.ownerEven v then
    (List.finRange n).foldl (fun acc u =>
      if G.edge v u then min acc (spmProg n G.bound (G.prio v) (f u)) else acc) top
  else
    (List.finRange n).foldl (fun acc u =>
      if G.edge v u then max acc (spmProg n G.bound (G.prio v) (f u)) else acc) 0

/-- Executable Small Progress Measures solver: iterates `spmLift G` `n * spmTop n G.bound` times
from the all-zero measure to compute the exact least fixpoint. -/
@[expose] def spmSolve {n : ℕ} (G : FinParityGame n) : Fin n → ℕ :=
  (spmLift G)^[n * spmTop n G.bound] (fun _ => 0)

theorem spmTop_eq (n bound : ℕ) : spmTop n bound = (n + 1) ^ (bound / 2) := by
  rfl

theorem spmProg_eq (n bound p x : ℕ) :
    spmProg n bound p x =
      if (n + 1) ^ (bound / 2) ≤ x then (n + 1) ^ (bound / 2)
      else if p % 2 = 0 then
        (x / (n + 1) ^ (bound / 2 - (p + 1) / 2)) * (n + 1) ^ (bound / 2 - (p + 1) / 2)
      else
        min ((n + 1) ^ (bound / 2))
          ((x / (n + 1) ^ (bound / 2 - (p + 1) / 2) + 1) *
            (n + 1) ^ (bound / 2 - (p + 1) / 2)) := by
  rfl

theorem spmLift_eq {n : ℕ} (G : FinParityGame n) (f : Fin n → ℕ) (v : Fin n) :
    spmLift G f v =
      if G.ownerEven v then
        (List.finRange n).foldl (fun acc u =>
          if G.edge v u then min acc (spmProg n G.bound (G.prio v) (f u)) else acc)
          (spmTop n G.bound)
      else
        (List.finRange n).foldl (fun acc u =>
          if G.edge v u then max acc (spmProg n G.bound (G.prio v) (f u)) else acc) 0 := by
  rfl

theorem spmSolve_eq {n : ℕ} (G : FinParityGame n) (v : Fin n) :
    spmSolve G v = (spmLift G)^[n * spmTop n G.bound] (fun _ => 0) v := by
  rfl

theorem spmTop_pos (n bound : ℕ) : 0 < spmTop n bound :=
  Nat.pow_pos (Nat.succ_pos n)

theorem spmProg_le_top (n bound p x : ℕ) : spmProg n bound p x ≤ spmTop n bound := by
  dsimp only [spmProg, spmTop]
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_trans (Nat.div_mul_le_self x _) (Nat.le_of_not_ge h1)
  · exact min_le_left _ _

theorem spmProg_mono (n bound p : ℕ) {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) :
    spmProg n bound p x₁ ≤ spmProg n bound p x₂ := by
  dsimp only [spmProg]
  split_ifs with h1 h2 h3
  · exact le_rfl
  · omega
  · omega
  · exact le_trans (Nat.div_mul_le_self x₁ _) (Nat.le_of_not_ge h1)
  · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hx)
  · exact min_le_left _ _
  · exact min_le_min le_rfl
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_div_right hx) 1))

private theorem spmProg_div_le {n bound p x y : ℕ} (hy : y < spmTop n bound)
    (hle : spmProg n bound p x ≤ y) :
    x < spmTop n bound ∧
    (p % 2 = 0 → x / (n + 1) ^ (bound / 2 - (p + 1) / 2) ≤
      y / (n + 1) ^ (bound / 2 - (p + 1) / 2)) ∧
    (p % 2 = 1 → x / (n + 1) ^ (bound / 2 - (p + 1) / 2) <
      y / (n + 1) ^ (bound / 2 - (p + 1) / 2)) := by
  dsimp only [spmProg, spmTop] at hle hy
  have hstr_pos : 0 < (n + 1) ^ (bound / 2 - (p + 1) / 2) := Nat.pow_pos (Nat.succ_pos n)
  have hx_lt : x < (n + 1) ^ (bound / 2) := by
    by_contra hge
    have h1 : (n + 1) ^ (bound / 2) ≤ x := Nat.le_of_not_lt hge
    simp only [h1, ↓reduceIte] at hle
    omega
  simp only [show ¬ ((n + 1) ^ (bound / 2) ≤ x) by omega, ↓reduceIte] at hle
  refine ⟨hx_lt, fun hev => ?_, fun hodd => ?_⟩
  · simp only [hev, ↓reduceIte] at hle
    exact (Nat.le_div_iff_mul_le hstr_pos).mpr hle
  · simp only [show p % 2 ≠ 0 by omega, ↓reduceIte] at hle
    have hmul : (x / (n + 1) ^ (bound / 2 - (p + 1) / 2) + 1) *
        (n + 1) ^ (bound / 2 - (p + 1) / 2) ≤ y := by
      rcases min_cases ((n + 1) ^ (bound / 2))
          ((x / (n + 1) ^ (bound / 2 - (p + 1) / 2) + 1) *
            (n + 1) ^ (bound / 2 - (p + 1) / 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hle; omega
      · rwa [hmin] at hle
    have hdiv := (Nat.le_div_iff_mul_le hstr_pos).mpr hmul
    omega

private theorem spmLift_le_top {n : ℕ} (G : FinParityGame n) (f : Fin n → ℕ) (v : Fin n) :
    spmLift G f v ≤ spmTop n G.bound := by
  dsimp only [spmLift]
  split_ifs
  · have haux : ∀ (l : List (Fin n)) (acc : ℕ), acc ≤ spmTop n G.bound →
        l.foldl (fun a u => if G.edge v u then min a (spmProg n G.bound (G.prio v) (f u)) else a)
          acc ≤ spmTop n G.bound := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x l ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · exact le_trans (min_le_left _ _) h
        · exact h
    exact haux _ _ le_rfl
  · have haux : ∀ (l : List (Fin n)) (acc : ℕ), acc ≤ spmTop n G.bound →
        l.foldl (fun a u => if G.edge v u then max a (spmProg n G.bound (G.prio v) (f u)) else a)
          acc ≤ spmTop n G.bound := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x l ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · exact max_le h (spmProg_le_top n G.bound (G.prio v) (f x))
        · exact h
    exact haux _ 0 (Nat.zero_le _)

private theorem spmLift_even_spec {n : ℕ} (G : FinParityGame n) (f : Fin n → ℕ) {v : Fin n}
    (hown : G.ownerEven v = true) :
    (∀ u, G.edge v u = true → spmLift G f v ≤ spmProg n G.bound (G.prio v) (f u)) ∧
    ∃ u, G.edge v u = true ∧ spmLift G f v = spmProg n G.bound (G.prio v) (f u) := by
  have hle : ∀ (l : List (Fin n)) (acc : ℕ),
      (l.foldl (fun a u => if G.edge v u then min a (spmProg n G.bound (G.prio v) (f u)) else a)
        acc ≤ acc) ∧
      (∀ u ∈ l, G.edge v u = true →
        l.foldl (fun a u => if G.edge v u then min a (spmProg n G.bound (G.prio v) (f u)) else a)
          acc ≤ spmProg n G.bound (G.prio v) (f u)) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := ih (if G.edge v x then min acc (spmProg n G.bound (G.prio v) (f x)) else acc)
      constructor
      · refine le_trans h1.1 ?_; split_ifs <;> simp
      · intro u hu hedge
        rw [List.mem_cons] at hu
        rcases hu with rfl | hul
        · refine le_trans h1.1 ?_; simp [hedge]
        · exact h1.2 u hul hedge
  have hex : ∀ (l : List (Fin n)) (acc : ℕ),
      (l.foldl (fun a u => if G.edge v u then min a (spmProg n G.bound (G.prio v) (f u)) else a)
        acc = acc) ∨
      ∃ u ∈ l, G.edge v u = true ∧
        l.foldl (fun a u => if G.edge v u then min a (spmProg n G.bound (G.prio v) (f u)) else a)
          acc = spmProg n G.bound (G.prio v) (f u) := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (if G.edge v x then min acc (spmProg n G.bound (G.prio v) (f x)) else acc) with
        hacc | ⟨u, hu, he, heq⟩
      · rw [hacc]
        cases hx : G.edge v x
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl trivial
        · simp only [↓reduceIte]
          rcases min_cases acc (spmProg n G.bound (G.prio v) (f x)) with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact Or.inl hm
          · exact Or.inr ⟨x, List.mem_cons_self .., hx, hm⟩
      · exact Or.inr ⟨u, List.mem_cons_of_mem x hu, he, heq⟩
  dsimp only [spmLift]
  simp only [hown, ↓reduceIte]
  refine ⟨fun u hu => (hle (List.finRange n) (spmTop n G.bound)).2 u (List.mem_finRange u) hu, ?_⟩
  rcases hex (List.finRange n) (spmTop n G.bound) with htop | ⟨u, _, he, heq⟩
  · obtain ⟨u, hu⟩ := G.serial v
    have h1 := (hle (List.finRange n) (spmTop n G.bound)).2 u (List.mem_finRange u) hu
    have h2 := spmProg_le_top n G.bound (G.prio v) (f u)
    rw [htop] at h1 ⊢
    exact ⟨u, hu, le_antisymm h1 h2⟩
  · exact ⟨u, he, heq⟩

private theorem spmLift_odd_spec {n : ℕ} (G : FinParityGame n) (f : Fin n → ℕ) {v : Fin n}
    (hown : G.ownerEven v = false) :
    (∀ u, G.edge v u = true → spmProg n G.bound (G.prio v) (f u) ≤ spmLift G f v) ∧
    (∀ M, (∀ u, G.edge v u = true → spmProg n G.bound (G.prio v) (f u) ≤ M) →
      spmLift G f v ≤ M) := by
  have hge : ∀ (l : List (Fin n)) (acc : ℕ),
      acc ≤ l.foldl (fun a u =>
        if G.edge v u then max a (spmProg n G.bound (G.prio v) (f u)) else a) acc ∧
      ∀ u ∈ l, G.edge v u = true →
        spmProg n G.bound (G.prio v) (f u) ≤
          l.foldl (fun a u =>
            if G.edge v u then max a (spmProg n G.bound (G.prio v) (f u)) else a) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := ih (if G.edge v x then max acc (spmProg n G.bound (G.prio v) (f x)) else acc)
      constructor
      · refine le_trans ?_ h1.1; split_ifs <;> simp
      · intro u hu hedge
        rw [List.mem_cons] at hu
        rcases hu with rfl | hul
        · refine le_trans ?_ h1.1; simp [hedge]
        · exact h1.2 u hul hedge
  have hub : ∀ (l : List (Fin n)) (acc M : ℕ), acc ≤ M →
      (∀ u ∈ l, G.edge v u = true → spmProg n G.bound (G.prio v) (f u) ≤ M) →
      l.foldl (fun a u =>
        if G.edge v u then max a (spmProg n G.bound (G.prio v) (f u)) else a) acc ≤ M := by
    intro l
    induction l with
    | nil => intro acc M h _; exact h
    | cons x l ih =>
      intro acc M hacc hall
      simp only [List.foldl_cons]
      apply ih
      · split_ifs with hx
        · exact max_le hacc (hall x (List.mem_cons_self ..) hx)
        · exact hacc
      · intro u hu; exact hall u (List.mem_cons_of_mem x hu)
  dsimp only [spmLift]
  simp only [hown, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun u hu => (hge (List.finRange n) 0).2 u (List.mem_finRange u) hu,
    fun M hM => hub (List.finRange n) 0 M (Nat.zero_le M) fun u _ hu => hM u hu⟩

private theorem spmLift_mono {n : ℕ} (G : FinParityGame n) {f₁ f₂ : Fin n → ℕ}
    (hle : ∀ v, f₁ v ≤ f₂ v) : ∀ v, spmLift G f₁ v ≤ spmLift G f₂ v := by
  intro v
  cases hown : G.ownerEven v
  · apply (spmLift_odd_spec G f₁ hown).2
    intro u hu
    exact le_trans (spmProg_mono n G.bound (G.prio v) (hle u))
      ((spmLift_odd_spec G f₂ hown).1 u hu)
  · obtain ⟨u, hu, heq⟩ := (spmLift_even_spec G f₂ hown).2
    rw [heq]
    exact le_trans ((spmLift_even_spec G f₁ hown).1 u hu)
      (spmProg_mono n G.bound (G.prio v) (hle u))

private theorem spmSolve_fixpoint {n : ℕ} (G : FinParityGame n) :
    spmLift G (spmSolve G) = spmSolve G := by
  let F : ℕ → Fin n → ℕ := fun k => (spmLift G)^[k] (fun _ => 0)
  have hF_succ : ∀ k, F (k + 1) = spmLift G (F k) := fun k => Function.iterate_succ_apply' _ k _
  have hF_mono : ∀ k v, F k v ≤ F (k + 1) v := by
    intro k
    induction k with
    | zero => intro v; exact Nat.zero_le _
    | succ k ih => intro v; rw [hF_succ, hF_succ]; exact spmLift_mono G ih v
  have hF_le_top : ∀ k v, F k v ≤ spmTop n G.bound := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k _ => intro v; rw [hF_succ]; exact spmLift_le_top G (F k) v
  let sumF : ℕ → ℕ := fun k => ∑ v : Fin n, F k v
  have hsum_le : ∀ k, sumF k ≤ n * spmTop n G.bound := by
    intro k
    calc sumF k ≤ ∑ _v : Fin n, spmTop n G.bound :=
          Finset.sum_le_sum fun v _ => hF_le_top k v
      _ = n * spmTop n G.bound := by simp
  have hstrict_of_ne : ∀ k, F (k + 1) ≠ F k → sumF k < sumF (k + 1) := by
    intro k hne
    have hex : ∃ v, F k v < F (k + 1) v := by
      by_contra hall
      push Not at hall
      apply hne
      funext v
      exact le_antisymm (hall v) (hF_mono k v)
    obtain ⟨v₀, hv₀⟩ := hex
    exact Finset.sum_lt_sum (fun v _ => hF_mono k v) ⟨v₀, Finset.mem_univ v₀, hv₀⟩
  by_contra hne
  have hall_ne : ∀ k ≤ n * spmTop n G.bound, F (k + 1) ≠ F k := by
    intro k hk heq
    have hconst : ∀ m ≥ k, F m = F k := by
      intro m hm
      induction m with
      | zero => rw [show k = 0 by omega]
      | succ m ih =>
        by_cases hmk : m + 1 = k
        · rw [hmk]
        · rw [hF_succ, ih (by omega), ← hF_succ, heq]
    apply hne
    dsimp only [spmSolve]
    rw [← Function.iterate_succ_apply' (spmLift G)]
    change F (n * spmTop n G.bound + 1) = F (n * spmTop n G.bound)
    rw [hconst (n * spmTop n G.bound + 1) (by omega), hconst (n * spmTop n G.bound) hk]
  have hsum_ge : ∀ k ≤ n * spmTop n G.bound + 1, k ≤ sumF k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstrict_of_ne k (hall_ne k (by omega))
      omega
  have hbig := hsum_ge (n * spmTop n G.bound + 1) le_rfl
  have hsm := hsum_le (n * spmTop n G.bound + 1)
  omega

/-- **Soundness of Small Progress Measures**: if `spmSolve G v < spmTop n G.bound`, then Even wins
from `v`. -/
theorem spmSolve_sound {n : ℕ} (G : FinParityGame n) {v : Fin n}
    (hlt : spmSolve G v < spmTop n G.bound) : G.EvenWins v := by
  classical
  have hfix := spmSolve_fixpoint G
  let σ : Fin n → Fin n := fun u =>
    if hown : G.ownerEven u = true then
      Classical.choose (spmLift_even_spec G (spmSolve G) hown).2
    else u
  apply G.evenWins_of_positional
  rw [G.evenWinsPositional_iff]
  refine ⟨σ, fun u hown => ?_, fun π h0 hplay hconf => ?_⟩
  · simp only [σ, hown, ↓reduceDIte]
    exact (Classical.choose_spec (spmLift_even_spec G (spmSolve G) hown).2).1
  · have hstep_le : ∀ t, spmProg n G.bound (G.prio (π t)) (spmSolve G (π (t + 1))) ≤
        spmSolve G (π t) := by
      intro t
      have hft : spmLift G (spmSolve G) (π t) = spmSolve G (π t) := congrFun hfix (π t)
      rw [← hft]
      cases hown : G.ownerEven (π t)
      · exact (spmLift_odd_spec G (spmSolve G) hown).1 (π (t + 1)) ((G.isPlay_iff π).mp hplay t)
      · have hc := hconf t hown
        simp only [σ, hown, ↓reduceDIte] at hc
        have hch := (Classical.choose_spec (spmLift_even_spec G (spmSolve G) hown).2).2
        rw [hc]
        exact le_of_eq hch.symm
    have hlt_all : ∀ t, spmSolve G (π t) < spmTop n G.bound := by
      intro t
      induction t with
      | zero => rw [h0]; exact hlt
      | succ t iht => exact (spmProg_div_le iht (hstep_le t)).1
    rw [G.evenWinsPlay_iff]
    by_contra hnot
    obtain ⟨m, hm_lt, hm_odd, hinf, T₀, hT₀⟩ :=
      (not_parityAccepts_iff (fun t => G.prio_lt (π t))).mp hnot
    let h := G.bound / 2
    let km := (m + 1) / 2
    let strM := (n + 1) ^ (h - km)
    have hdec : ∀ t ≥ T₀, spmSolve G (π (t + 1)) / strM ≤ spmSolve G (π t) / strM := by
      intro t ht
      have hge_m : m ≤ G.prio (π t) := hT₀ t ht
      let kp := (G.prio (π t) + 1) / 2
      have hkm_le_kp : km ≤ kp := by dsimp only [km, kp]; omega
      have hsub_le : h - kp ≤ h - km := by omega
      have hdiv_step : spmSolve G (π (t + 1)) / (n + 1) ^ (h - kp) ≤
          spmSolve G (π t) / (n + 1) ^ (h - kp) := by
        have hpr := spmProg_div_le (hlt_all t) (hstep_le t)
        rcases Nat.mod_two_eq_zero_or_one (G.prio (π t)) with hev | hodd
        · exact hpr.2.1 hev
        · exact Nat.le_of_lt (hpr.2.2 hodd)
      have hpow : strM = (n + 1) ^ (h - kp) * (n + 1) ^ ((h - km) - (h - kp)) := by
        dsimp only [strM]; rw [← Nat.pow_add, Nat.add_sub_of_le hsub_le]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hdiv_step
    have hstrict : ∀ t ≥ T₀, G.prio (π t) = m →
        spmSolve G (π (t + 1)) / strM < spmSolve G (π t) / strM := by
      intro t _ heq
      have hpr := spmProg_div_le (hlt_all t) (hstep_le t)
      rw [heq] at hpr
      exact hpr.2.2 hm_odd
    have hdesc_nat : ∀ k, ∃ t ≥ T₀, spmSolve G (π t) / strM + k ≤ spmSolve G (π T₀) / strM := by
      intro k
      induction k with
      | zero => exact ⟨T₀, le_rfl, by simp⟩
      | succ k ih =>
        obtain ⟨t₁, ht1, hle1⟩ := ih
        obtain ⟨t₂, ht2, hpm⟩ := hinf t₁
        have hle_12 : spmSolve G (π t₂) / strM ≤ spmSolve G (π t₁) / strM := by
          have hchain : ∀ d, spmSolve G (π (t₁ + d)) / strM ≤ spmSolve G (π t₁) / strM := by
            intro d; induction d with
            | zero => simp
            | succ d ihd => exact le_trans (hdec (t₁ + d) (by omega)) ihd
          simpa [Nat.add_sub_of_le ht2] using hchain (t₂ - t₁)
        have hst := hstrict t₂ (by omega) hpm
        exact ⟨t₂ + 1, by omega, by omega⟩
    obtain ⟨t, _, hcontra⟩ := hdesc_nat (spmSolve G (π T₀) / strM + 1)
    have hbad : spmSolve G (π T₀) / strM + 1 ≤ spmSolve G (π T₀) / strM :=
      le_trans (Nat.le_add_left _ _) hcontra
    omega

/-! ### Direct Construction of Bounded Progress Measures on Even-Cycle-Only Subgraphs -/

private theorem spmProg_add_mul {n h p d x : ℕ} {k : ℕ}
    (hj_le : (p + 1) / 2 ≥ h - k) (hd : d < n + 1) (hx : x < (n + 1) ^ k)
    (hprog_lt : spmProg n (2 * h + 1) p x < (n + 1) ^ k) (hkh : k < h) :
    spmProg n (2 * h + 1) p (d * (n + 1) ^ k + x) =
      d * (n + 1) ^ k + spmProg n (2 * h + 1) p x := by
  have hB_pos : 0 < n + 1 := Nat.succ_pos n
  have htop_eq : (2 * h + 1) / 2 = h := by omega
  let kp := (p + 1) / 2
  have hstr_le : h - kp ≤ k := by omega
  let stride := (n + 1) ^ (h - kp)
  have hstr_pos : 0 < stride := Nat.pow_pos hB_pos
  have hS_mul : (n + 1) ^ k = (n + 1) ^ (k - (h - kp)) * stride := by
    dsimp only [stride]; rw [← Nat.pow_add, Nat.sub_add_cancel hstr_le]
  have hx_lt_top : x < (n + 1) ^ h := by
    have hpow : (n + 1) ^ k ≤ (n + 1) ^ h := Nat.pow_le_pow_right hB_pos (by omega)
    omega
  have hdx_lt_top : d * (n + 1) ^ k + x < (n + 1) ^ h := by
    have h1 : d * (n + 1) ^ k + x < (d + 1) * (n + 1) ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (d + 1) * (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
      rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hd
    have h3 : (n + 1) ^ (k + 1) ≤ (n + 1) ^ h := Nat.pow_le_pow_right hB_pos (by omega)
    omega
  have hdiv_add : (d * (n + 1) ^ k + x) / stride =
      d * (n + 1) ^ (k - (h - kp)) + x / stride := by
    rw [hS_mul, ← Nat.mul_assoc, Nat.mul_comm _ stride, Nat.mul_add_div hstr_pos]
  dsimp only [spmProg]
  simp only [htop_eq, show ¬ ((n + 1) ^ h ≤ d * (n + 1) ^ k + x) by omega,
    show ¬ ((n + 1) ^ h ≤ x) by omega, ↓reduceIte]
  dsimp only [spmProg] at hprog_lt
  simp only [htop_eq, show ¬ ((n + 1) ^ h ≤ x) by omega, ↓reduceIte] at hprog_lt
  by_cases hev : p % 2 = 0
  · simp only [hev, ↓reduceIte]
    change (d * (n + 1) ^ k + x) / stride * stride =
      d * (n + 1) ^ k + x / stride * stride
    rw [hdiv_add, Nat.add_mul, Nat.mul_assoc, ← hS_mul]
  · simp only [hev, ↓reduceIte] at hprog_lt ⊢
    change min ((n + 1) ^ h) (((d * (n + 1) ^ k + x) / stride + 1) * stride) =
      d * (n + 1) ^ k + min ((n + 1) ^ h) ((x / stride + 1) * stride)
    change min ((n + 1) ^ h) ((x / stride + 1) * stride) < (n + 1) ^ k at hprog_lt
    have hstep_lt : (x / stride + 1) * stride < (n + 1) ^ k := by
      rcases min_cases ((n + 1) ^ h) ((x / stride + 1) * stride) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hprog_lt
        have : (n + 1) ^ k ≤ (n + 1) ^ h := Nat.pow_le_pow_right hB_pos (by omega)
        omega
      · rwa [hm] at hprog_lt
    have hlt_top1 : (x / stride + 1) * stride < (n + 1) ^ h := lt_of_lt_of_le hstep_lt
      (Nat.pow_le_pow_right hB_pos (by omega))
    have hmul_eq : ((d * (n + 1) ^ k + x) / stride + 1) * stride =
        d * (n + 1) ^ k + (x / stride + 1) * stride := by
      rw [hdiv_add, Nat.add_assoc, Nat.add_mul, Nat.mul_assoc, ← hS_mul]
    rw [hmul_eq, min_eq_right (Nat.le_of_lt hlt_top1)]
    have hlt_top2 : d * (n + 1) ^ k + (x / stride + 1) * stride < (n + 1) ^ h := by
      have h1 : d * (n + 1) ^ k + (x / stride + 1) * stride < (d + 1) * (n + 1) ^ k := by
        rw [Nat.add_mul d 1 ((n + 1) ^ k), Nat.one_mul]; exact Nat.add_lt_add_left hstep_lt _
      have h2 : (d + 1) * (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
        rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hd
      have h3 : (n + 1) ^ (k + 1) ≤ (n + 1) ^ h := Nat.pow_le_pow_right hB_pos (by omega)
      omega
    exact min_eq_right (Nat.le_of_lt hlt_top2)

/-- Every finite subgraph `(U, next)` on `Fin n` with priorities in `[2 * j, 2 * h]` and no
odd-minimum-priority cycle admits a bounded Small Progress Measure `μ < (n + 1) ^ (h - j)`. -/
private theorem exists_spm_of_no_odd_cycle {n h : ℕ} :
    ∀ (k j : ℕ), j + k = h →
    ∀ (U : Finset (Fin n)) (next : Fin n → Fin n → Bool) (prio : Fin n → ℕ),
      (∀ v ∈ U, 2 * j ≤ prio v ∧ prio v ≤ 2 * h) →
      (∀ (c : ℕ → Fin n) (len : ℕ), 0 < len →
        (∀ t < len, c t ∈ U ∧ next (c t) (c (t + 1)) = true) →
        c len = c 0 →
        ∃ t < len, prio (c t) % 2 = 0 ∧ ∀ t' < len, prio (c t) ≤ prio (c t')) →
      ∃ μ : Fin n → ℕ,
        (∀ v ∈ U, μ v < (n + 1) ^ k) ∧
        (∀ v ∈ U, ∀ w ∈ U, next v w = true → spmProg n (2 * h + 1) (prio v) (μ w) ≤ μ v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro j hjh U next prio hrange _
    refine ⟨fun _ => 0, fun _ _ => by simp, fun v hv w _ _ => ?_⟩
    have hp : prio v = 2 * h := by have := hrange v hv; omega
    dsimp only [spmProg]
    have htop : (2 * h + 1) / 2 = h := by omega
    have hpos : 0 < (n + 1) ^ h := Nat.pow_pos (Nat.succ_pos n)
    simp only [htop, show ¬ ((n + 1) ^ h ≤ 0) by omega, ↓reduceIte, hp,
      show (2 * h) % 2 = 0 by omega, Nat.zero_div, Nat.zero_mul, le_rfl]
  | succ k ih =>
    intro j hjh U next prio hrange hnocyc
    let S := (n + 1) ^ k
    have hB_pos : 0 < n + 1 := Nat.succ_pos n
    have hS_pos : 0 < S := Nat.pow_pos hB_pos
    have htop_eq : (2 * h + 1) / 2 = h := by omega
    let Ej := U.filter (fun v => prio v = 2 * j)
    let U₁ := U.filter (fun v => 2 * j < prio v)
    let O := U.filter (fun v => prio v = 2 * j + 1)
    have hOU₁ : O ⊆ U₁ := fun v hv => by
      simp only [O, U₁, Finset.mem_filter] at hv ⊢; exact ⟨hv.1, by omega⟩
    let HasOPath : ℕ → Fin n → Prop := fun m v =>
      ∃ (L : ℕ) (p : ℕ → Fin n), p 0 = v ∧
        (∀ t ≤ L, p t ∈ U₁) ∧
        (∀ t < L, next (p t) (p (t + 1)) = true) ∧
        ((List.range (L + 1)).filter (fun t => decide (p t ∈ O))).length = m
    have hOpath_le : ∀ m v, HasOPath m v → m ≤ O.card := by
      rintro m v ⟨L, p, _, hpU1, hpE, hlen⟩
      let idxs := (List.range (L + 1)).filter (fun t => decide (p t ∈ O))
      have hnodup_p : (idxs.map p).Nodup := by
        rw [List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)]
        intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        wlog hlt : t₁ < t₂ generalizing t₁ t₂
        · exact this t₂ ht₂ t₁ ht₁ heq.symm (by omega) (by omega)
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht₁ ht₂
        let c : ℕ → Fin n := fun t => p (t₁ + t)
        have hc_cyc := hnocyc c (t₂ - t₁) (by omega) (fun t ht =>
          ⟨(Finset.mem_filter.mp (hpU1 (t₁ + t) (by omega))).1,
            by simpa [c, Nat.add_assoc] using hpE (t₁ + t) (by omega)⟩)
          (by dsimp only [c]; rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]; exact heq.symm)
        obtain ⟨t₀, ht₀, hev, hmin⟩ := hc_cyc
        have h1 : prio (c t₀) ≤ prio (c 0) := hmin 0 (by omega)
        have h2 : prio (c 0) = 2 * j + 1 := (Finset.mem_filter.mp ht₁.2).2
        have h3 : 2 * j < prio (c t₀) := (Finset.mem_filter.mp (hpU1 (t₁ + t₀) (by omega))).2
        omega
      have hsub : (idxs.map p).toFinset ⊆ O := by
        intro x hx
        rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        simp only [idxs, List.mem_filter, decide_eq_true_eq] at ht
        exact ht.2
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup_p, List.length_map] at hc
      dsimp only [idxs] at hc
      omega
    have hOpath_base : ∀ v ∈ U₁, HasOPath (if v ∈ O then 1 else 0) v := by
      intro v hv
      refine ⟨0, fun _ => v, rfl, fun t ht => by rw [show t = 0 by omega]; exact hv,
        fun t ht => by omega, ?_⟩
      by_cases hvO : v ∈ O <;> simp [hvO]
    let r₀ : Fin n → ℕ := fun v => Nat.findGreatest (fun m => HasOPath m v) O.card
    have hr₀_spec : ∀ v ∈ U₁, HasOPath (r₀ v) v ∧ r₀ v ≤ O.card ∧
        ∀ m, HasOPath m v → m ≤ r₀ v := by
      intro v hv
      have h0 := hOpath_base v hv
      have hle0 : (if v ∈ O then 1 else 0) ≤ O.card := hOpath_le _ v h0
      refine ⟨Nat.findGreatest_spec (P := fun m => HasOPath m v) hle0 h0,
        Nat.findGreatest_le O.card, fun m hm =>
          Nat.le_findGreatest (hOpath_le m v hm) hm⟩
    have hr₀_step : ∀ v ∈ U₁, ∀ w ∈ U₁, next v w = true →
        r₀ w + (if v ∈ O then 1 else 0) ≤ r₀ v := by
      intro v hv w hw hedge
      obtain ⟨L, p, hp0, hpU1, hpE, hlen⟩ := (hr₀_spec w hw).1
      apply (hr₀_spec v hv).2.2
      refine ⟨L + 1, fun t => if t = 0 then v else p (t - 1), rfl, ?_, ?_, ?_⟩
      · intro t ht; dsimp only; split_ifs with h0
        · exact hv
        · exact hpU1 (t - 1) (by omega)
      · intro t ht
        dsimp only
        by_cases h0 : t = 0
        · subst h0
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, hp0]
          exact hedge
        · simp only [h0, show t + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
          have ht1 : t - 1 + 1 = t := by omega
          simpa [ht1] using hpE (t - 1) (by omega)
      · have hsplit : List.range (L + 2) = 0 :: (List.range (L + 1)).map Nat.succ :=
          List.range_succ_eq_map
        rw [hsplit, List.filter_cons]
        have hfm : ((List.range (L + 1)).map Nat.succ).filter
            (fun t => decide ((if t = 0 then v else p (t - 1)) ∈ O)) =
            ((List.range (L + 1)).filter (fun t => decide (p t ∈ O))).map Nat.succ := by
          rw [List.filter_map]
          rfl
        by_cases hvO : v ∈ O <;> simp [hvO, hfm, hlen]
    have hr₀_O_pos : ∀ v ∈ O, 1 ≤ r₀ v := fun v hv => by
      have h := (hr₀_spec v (hOU₁ hv)).2.2 1 (by simpa [hv] using hOpath_base v (hOU₁ hv))
      exact h
    let shift : ℕ := if Ej.Nonempty then 1 else 0
    let rk : Fin n → ℕ := fun v => if v ∈ Ej then 0 else r₀ v + shift
    have hrk_lt_B : ∀ v ∈ U₁, rk v < n + 1 := by
      intro v hv
      have hnEj : v ∉ Ej := fun h => by
        simp only [Ej, U₁, Finset.mem_filter] at h hv; omega
      simp only [rk, hnEj, ↓reduceIte]
      have hrle : r₀ v ≤ O.card := (hr₀_spec v hv).2.1
      by_cases hEj : Ej.Nonempty
      · simp only [shift, hEj, ↓reduceIte]
        have hdisj : Disjoint O Ej := Finset.disjoint_left.mpr fun x h1 h2 => by
          simp only [O, Ej, Finset.mem_filter] at h1 h2; omega
        have hsub : O ∪ Ej ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hc
        have hEj_pos : 0 < Ej.card := Finset.card_pos.mpr hEj
        have hUle : U.card ≤ n := by
          simpa using Finset.card_le_univ U
        omega
      · simp only [shift, hEj, ↓reduceIte]
        have hOle : O.card ≤ n := by simpa using Finset.card_le_univ O
        omega
    have hlevel : ∀ d, ∃ μd : Fin n → ℕ,
        (∀ v ∈ U₁.filter (fun x => rk x = d), μd v < S) ∧
        (∀ v ∈ U₁.filter (fun x => rk x = d), ∀ w ∈ U₁.filter (fun x => rk x = d),
          v ∉ O → next v w = true → spmProg n (2 * h + 1) (prio v) (μd w) ≤ μd v) := by
      intro d
      let Ld := U₁.filter (fun x => rk x = d)
      let nextd : Fin n → Fin n → Bool := fun v w => if v ∈ O then false else next v w
      let priod : Fin n → ℕ := fun v => if v ∈ O then 2 * (j + 1) else prio v
      obtain ⟨μd, hμd_lt, hμd_prog⟩ := ih (j + 1) (by omega) Ld nextd priod
        (fun v hv => by
          simp only [Ld, U₁, Finset.mem_filter] at hv
          dsimp only [priod]
          split_ifs with hvO
          · omega
          · have hneq : prio v ≠ 2 * j + 1 := fun heq => hvO (Finset.mem_filter.mpr ⟨hv.1.1, heq⟩)
            have hr := hrange v hv.1.1
            omega)
        (fun c len hlen hsteps hcyc => by
          have hnoO : ∀ t < len, c t ∉ O := by
            intro t ht hO
            have := (hsteps t ht).2
            simp [nextd, hO] at this
          obtain ⟨t, ht, hev, hmin⟩ := hnocyc c len hlen (fun t ht => by
            have hs := hsteps t ht
            have hmemU : c t ∈ U := (Finset.mem_filter.mp (Finset.mem_filter.mp hs.1).1).1
            have hnO := hnoO t ht
            exact ⟨hmemU, by simpa [nextd, hnO] using hs.2⟩) hcyc
          refine ⟨t, ht, ?_, fun t' ht' => ?_⟩
          · simp [priod, hnoO t ht, hev]
          · simp [priod, hnoO t ht, hnoO t' ht', hmin t' ht'])
      refine ⟨μd, hμd_lt, fun v hv w hw hvO hedge => ?_⟩
      have hp := hμd_prog v hv w hw (by simp [nextd, hvO, hedge])
      simpa [priod, hvO] using hp
    let μLev : ℕ → Fin n → ℕ := fun d => Classical.choose (hlevel d)
    have hμLev_lt : ∀ d, ∀ v ∈ U₁.filter (fun x => rk x = d), μLev d v < S :=
      fun d => (Classical.choose_spec (hlevel d)).1
    have hμLev_prog : ∀ d, ∀ v ∈ U₁.filter (fun x => rk x = d),
        ∀ w ∈ U₁.filter (fun x => rk x = d), v ∉ O → next v w = true →
        spmProg n (2 * h + 1) (prio v) (μLev d w) ≤ μLev d v :=
      fun d => (Classical.choose_spec (hlevel d)).2
    let μ : Fin n → ℕ := fun v =>
      if v ∈ Ej then 0 else rk v * S + (if v ∈ O then 0 else μLev (rk v) v)
    have hμ_lt : ∀ v ∈ U, μ v < (n + 1) ^ (k + 1) := by
      intro v hv
      by_cases hvEj : v ∈ Ej
      · simp only [μ, hvEj, ↓reduceIte]; exact Nat.pow_pos hB_pos
      · have hvU1 : v ∈ U₁ := by
          have hr := hrange v hv
          have hneq : prio v ≠ 2 * j := fun heq => hvEj (Finset.mem_filter.mpr ⟨hv, heq⟩)
          exact Finset.mem_filter.mpr ⟨hv, by omega⟩
        simp only [μ, hvEj, ↓reduceIte]
        have hrk := hrk_lt_B v hvU1
        have hlow : (if v ∈ O then 0 else μLev (rk v) v) < S := by
          split_ifs with hvO
          · exact hS_pos
          · exact hμLev_lt (rk v) v (Finset.mem_filter.mpr ⟨hvU1, rfl⟩)
        have h1 : rk v * S + (if v ∈ O then 0 else μLev (rk v) v) < (rk v + 1) * S := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (rk v + 1) * S ≤ (n + 1) ^ (k + 1) := by
          dsimp only [S]; rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hrk
        omega
    refine ⟨μ, hμ_lt, fun v hv w hw hedge => ?_⟩
    have hμw_lt_top : μ w < (n + 1) ^ h := by
      have h1 := hμ_lt w hw
      have h2 : (n + 1) ^ (k + 1) ≤ (n + 1) ^ h := Nat.pow_le_pow_right hB_pos (by omega)
      omega
    by_cases hvEj : v ∈ Ej
    · have hpv : prio v = 2 * j := (Finset.mem_filter.mp hvEj).2
      have hμv : μ v = 0 := by simp [μ, hvEj]
      rw [hμv]
      dsimp only [spmProg]
      have hsub : h - (prio v + 1) / 2 = k + 1 := by omega
      simp only [htop_eq, show ¬ ((n + 1) ^ h ≤ μ w) by omega, ↓reduceIte,
        show prio v % 2 = 0 by omega, hsub]
      rw [Nat.div_eq_of_lt (hμ_lt w hw), Nat.zero_mul]
    · have hvU1 : v ∈ U₁ := by
        have hr := hrange v hv
        have hneq : prio v ≠ 2 * j := fun heq => hvEj (Finset.mem_filter.mpr ⟨hv, heq⟩)
        exact Finset.mem_filter.mpr ⟨hv, by omega⟩
      by_cases hvO : v ∈ O
      · have hpv : prio v = 2 * j + 1 := (Finset.mem_filter.mp hvO).2
        have hμv : μ v = rk v * S := by simp [μ, hvEj, hvO]
        rw [hμv]
        dsimp only [spmProg]
        have hsub : h - (prio v + 1) / 2 = k := by omega
        simp only [htop_eq, show ¬ ((n + 1) ^ h ≤ μ w) by omega, ↓reduceIte,
          show prio v % 2 ≠ 0 by omega, hsub]
        refine le_trans (min_le_right _ _) ?_
        apply Nat.mul_le_mul_right S
        by_cases hwEj : w ∈ Ej
        · have hμw0 : μ w = 0 := by simp [μ, hwEj]
          rw [hμw0, Nat.zero_div]
          have h1 : 1 ≤ r₀ v := hr₀_O_pos v hvO
          simp only [rk, hvEj, ↓reduceIte]; omega
        · have hwU1 : w ∈ U₁ := by
            have hr := hrange w hw
            have hneq : prio w ≠ 2 * j := fun heq => hwEj (Finset.mem_filter.mpr ⟨hw, heq⟩)
            exact Finset.mem_filter.mpr ⟨hw, by omega⟩
          have hμw_div : μ w / S = rk w := by
            simp only [μ, hwEj, ↓reduceIte]
            have hlow : (if w ∈ O then 0 else μLev (rk w) w) < S := by
              split_ifs with hwO
              · exact hS_pos
              · exact hμLev_lt (rk w) w (Finset.mem_filter.mpr ⟨hwU1, rfl⟩)
            rw [Nat.mul_comm (rk w) S, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hlow, Nat.add_zero]
          rw [hμw_div]
          have hst := hr₀_step v hvU1 w hwU1 hedge
          simp only [hvO, ↓reduceIte] at hst
          simp only [rk, hvEj, hwEj, ↓reduceIte]
          omega
      · have hpv_ge : 2 * (j + 1) ≤ prio v := by
          have hr := hrange v hv
          have h1 : prio v ≠ 2 * j := fun heq => hvEj (Finset.mem_filter.mpr ⟨hv, heq⟩)
          have h2 : prio v ≠ 2 * j + 1 := fun heq => hvO (Finset.mem_filter.mpr ⟨hv, heq⟩)
          omega
        have hμv : μ v = rk v * S + μLev (rk v) v := by simp [μ, hvEj, hvO]
        rw [hμv]
        have hdrop_case : μ w < rk v * S → spmProg n (2 * h + 1) (prio v) (μ w) ≤ rk v * S := by
          intro hlt_w
          let kp := (prio v + 1) / 2
          have hstr_le : h - kp ≤ k := by omega
          let stride := (n + 1) ^ (h - kp)
          have hstr_pos : 0 < stride := Nat.pow_pos hB_pos
          have hS_mul : S = (n + 1) ^ (k - (h - kp)) * stride := by
            dsimp only [S, stride]; rw [← Nat.pow_add, Nat.sub_add_cancel hstr_le]
          dsimp only [spmProg]
          simp only [htop_eq, show ¬ ((n + 1) ^ h ≤ μ w) by omega, ↓reduceIte]
          by_cases hev : prio v % 2 = 0
          · simp only [hev, ↓reduceIte]
            exact le_trans (Nat.div_mul_le_self (μ w) _) (Nat.le_of_lt hlt_w)
          · simp only [hev, ↓reduceIte]
            refine le_trans (min_le_right _ _) ?_
            change (μ w / stride + 1) * stride ≤ rk v * S
            rw [hS_mul, ← Nat.mul_assoc]
            apply Nat.mul_le_mul_right stride
            have hlt_div : μ w / stride < rk v * (n + 1) ^ (k - (h - kp)) := by
              rw [Nat.div_lt_iff_lt_mul hstr_pos, Nat.mul_assoc, ← hS_mul]
              exact hlt_w
            omega
        by_cases hwEj : w ∈ Ej
        · have hEj_ne : Ej.Nonempty := ⟨w, hwEj⟩
          have hrkv_pos : 1 ≤ rk v := by simp [rk, hvEj, shift, hEj_ne]
          have hμw0 : μ w = 0 := by simp [μ, hwEj]
          have hlt_w : μ w < rk v * S := by rw [hμw0]; exact Nat.mul_pos hrkv_pos hS_pos
          exact le_trans (hdrop_case hlt_w) (Nat.le_add_right _ _)
        · have hwU1 : w ∈ U₁ := by
            have hr := hrange w hw
            have hneq : prio w ≠ 2 * j := fun heq => hwEj (Finset.mem_filter.mpr ⟨hw, heq⟩)
            exact Finset.mem_filter.mpr ⟨hw, by omega⟩
          have hrk_le : rk w ≤ rk v := by
            have hst := hr₀_step v hvU1 w hwU1 hedge
            simp only [hvO, ↓reduceIte, Nat.add_zero] at hst
            simp only [rk, hvEj, hwEj, ↓reduceIte]
            omega
          by_cases hrk_lt : rk w < rk v
          · have hlt_w : μ w < rk v * S := by
              simp only [μ, hwEj, ↓reduceIte]
              have hlow : (if w ∈ O then 0 else μLev (rk w) w) < S := by
                split_ifs with hwO
                · exact hS_pos
                · exact hμLev_lt (rk w) w (Finset.mem_filter.mpr ⟨hwU1, rfl⟩)
              have h1 : rk w * S + (if w ∈ O then 0 else μLev (rk w) w) < (rk w + 1) * S := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (rk w + 1) * S ≤ rk v * S := Nat.mul_le_mul_right S hrk_lt
              omega
            exact le_trans (hdrop_case hlt_w) (Nat.le_add_right _ _)
          · have hrk_eq : rk w = rk v := by omega
            have hvL : v ∈ U₁.filter (fun x => rk x = rk v) := Finset.mem_filter.mpr ⟨hvU1, rfl⟩
            have hwL : w ∈ U₁.filter (fun x => rk x = rk v) := Finset.mem_filter.mpr ⟨hwU1, hrk_eq⟩
            have hprog_lev := hμLev_prog (rk v) v hvL w hwL hvO hedge
            have hμv_lt : μLev (rk v) v < S := hμLev_lt (rk v) v hvL
            have hμw_lt : μLev (rk v) w < S := hμLev_lt (rk v) w hwL
            have hμw_le : μ w ≤ rk v * S + μLev (rk v) w := by
              simp only [μ, hwEj, ↓reduceIte, hrk_eq]
              split_ifs
              · exact Nat.le_add_right _ _
              · exact le_rfl
            calc spmProg n (2 * h + 1) (prio v) (μ w)
                ≤ spmProg n (2 * h + 1) (prio v) (rk v * S + μLev (rk v) w) :=
                  spmProg_mono n (2 * h + 1) (prio v) hμw_le
              _ = rk v * S + spmProg n (2 * h + 1) (prio v) (μLev (rk v) w) :=
                  spmProg_add_mul (by omega) (hrk_lt_B v hvU1) hμw_lt
                    (lt_of_le_of_lt hprog_lev hμv_lt) (by omega)
              _ ≤ rk v * S + μLev (rk v) v := Nat.add_le_add_left hprog_lev _

/-- **Completeness of Small Progress Measures**: if Even wins from `v`, then
`spmSolve G v < spmTop n G.bound`. -/
theorem spmSolve_complete {n : ℕ} (G : FinParityGame n) {v : Fin n}
    (hwin : G.EvenWins v) : spmSolve G v < spmTop n G.bound := by
  classical
  obtain ⟨W₀, W₁, σ, τ, hWu, hWd, hσ0, hτ0, hσ1, hτ1, hwin0, hwin1⟩ :=
    zielonka_positional_determinacy G
  have hvW0 : v ∈ W₀ := by
    by_contra hnot
    have hvW1 : v ∈ W₁ := by
      have : v ∈ W₀ ∪ W₁ := by rw [hWu]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_left hnot
    have hodd : G.OddWinsPositional v := by
      rw [G.oddWinsPositional_iff]
      let τ' : Fin n → Fin n := fun u =>
        if hu : u ∈ W₁ then τ u else Classical.choose (G.serial u)
      refine ⟨τ', fun u hown => ?_, fun π h0 hplay hconf => ?_⟩
      · dsimp only [τ']; split_ifs with hu
        · exact (hσ1 u hu hown).2
        · exact Classical.choose_spec (G.serial u)
      · have hstay : ∀ t, π t ∈ W₁ := by
          intro t; induction t with
          | zero => rw [h0]; exact hvW1
          | succ t iht =>
            by_cases hown : G.ownerEven (π t) = false
            · rw [hconf t hown]; simp only [τ', iht, ↓reduceDIte]; exact (hσ1 _ iht hown).1
            · exact hτ1 _ iht (Bool.eq_true_of_not_eq_false hown) _ ((G.isPlay_iff π).mp hplay t)
        exact hwin1 v hvW1 π h0 hplay fun t hown => by
          have hc := hconf t hown; simp only [τ', hstay t, ↓reduceDIte] at hc; exact hc
    exact G.not_evenWins_of_oddWinsPositional hodd hwin
  let h := G.bound / 2
  let nextσ : Fin n → Fin n → Bool := fun u w =>
    if G.ownerEven u then decide (w = σ u) else G.edge u w
  have hnocyc : ∀ (c : ℕ → Fin n) (len : ℕ), 0 < len →
      (∀ t < len, c t ∈ W₀ ∧ nextσ (c t) (c (t + 1)) = true) →
      c len = c 0 →
      ∃ t < len, G.prio (c t) % 2 = 0 ∧ ∀ t' < len, G.prio (c t) ≤ G.prio (c t') := by
    intro c len hlen hsteps hcyc
    let π : ℕ → Fin n := fun t => c (t % len)
    have hπ0 : π 0 ∈ W₀ := by simp only [π, Nat.zero_mod]; exact (hsteps 0 hlen).1
    have hstep_mod : ∀ t, nextσ (π t) (π (t + 1)) = true := by
      intro t
      have hm : t % len < len := Nat.mod_lt t hlen
      have hsucc : c ((t + 1) % len) = c (t % len + 1) := by
        by_cases hlast : t % len + 1 = len
        · have hdvd : len ∣ t + 1 := by
            have := Nat.div_add_mod t len
            exact ⟨t / len + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
          rw [Nat.mod_eq_zero_of_dvd hdvd, hlast, hcyc]
        · have hmod : (t + 1) % len = t % len + 1 := by
            have h1 := Nat.div_add_mod t len
            have h2 : t + 1 = len * (t / len) + (t % len + 1) := by omega
            rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
      dsimp only [π]
      rw [hsucc]
      exact (hsteps (t % len) hm).2
    have hπ_play : G.IsPlay π := by
      rw [G.isPlay_iff]
      intro t
      have hs := hstep_mod t
      have hmem := (hsteps (t % len) (Nat.mod_lt t hlen)).1
      dsimp only [nextσ] at hs
      cases hown : G.ownerEven (π t)
      · simpa [hown] using hs
      · simp only [hown, ↓reduceIte, decide_eq_true_eq] at hs
        rw [hs]
        exact (hσ0 (π t) hmem hown).2
    have hπ_conf : ∀ t, G.ownerEven (π t) = true → π (t + 1) = σ (π t) := by
      intro t hown
      have hs := hstep_mod t
      simpa [nextσ, hown] using hs
    have hwinπ := hwin0 (π 0) hπ0 π rfl hπ_play hπ_conf
    rw [G.evenWinsPlay_iff, parityAccepts_iff] at hwinπ
    obtain ⟨m, hm_ev, hm_inf, N, hN⟩ := hwinπ
    obtain ⟨t₁, ht₁, hpt₁⟩ := hm_inf N
    refine ⟨t₁ % len, Nat.mod_lt t₁ hlen, ?_, fun t' ht' => ?_⟩
    · change G.prio (π t₁) % 2 = 0; rw [hpt₁]; exact hm_ev
    · change G.prio (π t₁) ≤ G.prio (c t')
      rw [hpt₁]
      have hge := hN (N * len + t')
        (le_trans (Nat.le_mul_of_pos_right N hlen) (Nat.le_add_right _ _))
      have hmod : (N * len + t') % len = t' := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
      simpa [π, hmod] using hge
  obtain ⟨μ, hμ_lt, hμ_prog⟩ :=
    exists_spm_of_no_odd_cycle (n := n) (h := h) h 0 (Nat.zero_add h) W₀ nextσ G.prio
      (fun u _ => ⟨Nat.zero_le _, by have := G.prio_lt u; omega⟩) hnocyc
  let μFull : Fin n → ℕ := fun u => if u ∈ W₀ then μ u else spmTop n G.bound
  have hprog_eq : ∀ p x, spmProg n G.bound p x = spmProg n (2 * h + 1) p x := by
    intro p x; dsimp only [spmProg]; simp only [show (2 * h + 1) / 2 = h by omega]; rfl
  have hpost : ∀ u, spmLift G μFull u ≤ μFull u := by
    intro u
    by_cases huW0 : u ∈ W₀
    · simp only [μFull, huW0, ↓reduceIte]
      cases hown : G.ownerEven u
      · apply (spmLift_odd_spec G μFull hown).2
        intro w hedge
        have hwW0 : w ∈ W₀ := hτ0 u huW0 hown w hedge
        simp only [μFull, hwW0, ↓reduceIte]
        rw [hprog_eq]
        exact hμ_prog u huW0 w hwW0 (by simp [nextσ, hown, hedge])
      · obtain ⟨hσW0, hσedge⟩ := hσ0 u huW0 hown
        refine le_trans ((spmLift_even_spec G μFull hown).1 (σ u) hσedge) ?_
        simp only [μFull, hσW0, ↓reduceIte]
        rw [hprog_eq]
        exact hμ_prog u huW0 (σ u) hσW0 (by simp [nextσ, hown])
    · simp only [μFull, huW0, ↓reduceIte]
      exact spmLift_le_top G μFull u
  have hiter_le : ∀ k u, (spmLift G)^[k] (fun _ => 0) u ≤ μFull u := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply']
      exact le_trans (spmLift_mono G ih u) (hpost u)
  have hle_v := hiter_le (n * spmTop n G.bound) v
  simp only [μFull, hvW0, ↓reduceIte] at hle_v
  exact lt_of_le_of_lt hle_v (hμ_lt v hvW0)

/-- **Small Progress Measures Exact Characterization**: `spmSolve G v < spmTop n G.bound` holds if
and only if player Even wins the finite min-parity game `G` from vertex `v`. -/
theorem spmSolve_lt_top_iff {n : ℕ} (G : FinParityGame n) (v : Fin n) :
    spmSolve G v < spmTop n G.bound ↔ G.EvenWins v :=
  ⟨spmSolve_sound G, spmSolve_complete G⟩

end Papers.arxiv_2207_09707
