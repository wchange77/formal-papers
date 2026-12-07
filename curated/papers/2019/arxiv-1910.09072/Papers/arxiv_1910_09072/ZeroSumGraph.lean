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

public import Papers.arxiv_1910_09072.PreimageBMC
public import Papers.arxiv_1910_09072.BuchiComplement

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Zero-Sum Reachability in Finite ℤ-Weighted Graphs and Computable NBA Equivalence

This module provides two reusable computable decision primitives for **Theorem 3
(`thm:AlurFiliotTrivedi12`, `main.tex:998-1002`)**:

1. **Zero-sum walk decidability (`zeroSumReachBool`, `zeroSumReachBool_iff`)**: Given a finite
   directed graph on `Fin N` with integer edge weights in `[-M, M]`, there exists a zero-sum walk
   from `u` to `v` if and only if there exists one whose intermediate running sums stay strictly
   within `±(M + 1) * (2 * (M + 1) * N² + 1)` (proved via a minimal-length pigeonhole shortcut),
   yielding a computable finite-graph reachability decision procedure.
2. **Computable Büchi complement and language equality (`kvComplComp`, `FinNBA.langEqBool`)**:
   Equips the Kupferman–Vardi complement automaton of `BuchiComplement.lean` with an explicit
   computable state equivalence (`kvStateEquiv`) and proves `FinNBA.langEqBool_iff`.

## Main definitions
- `Papers.arxiv_1910_09072.HasZeroSumWalk`, `zeroSumBound`, `zeroSumReachBool`: zero-sum walk
  predicate, explicit prefix-sum bound, and computable decision procedure.
- `Papers.arxiv_1910_09072.kvComplComp`, `FinNBA.langEqBool`: computable Büchi complement and
  ω-language equality decision procedure for `FinNBA`.

## Main results
- `Papers.arxiv_1910_09072.zeroSumReachBool_iff`:
  `zeroSumReachBool edge u v = true ↔ HasZeroSumWalk edge u v`.
- `Papers.arxiv_1910_09072.kvComplComp_lang`: `(kvComplComp B).lang = (B.lang)ᶜ`.
- `Papers.arxiv_1910_09072.FinNBA.langEqBool_iff`:
  `B₁.langEqBool B₂ = true ↔ B₁.lang = B₂.lang`.
-/

namespace Papers.arxiv_1910_09072

open Cslib Filter

public section

/-! ### Zero-Sum Reachability in Finite ℤ-Weighted Directed Graphs -/

/-- Prefix sum of edge weights `((dw i).val : ℤ) - M` along the first `k` steps of a walk. -/
@[expose] def walkSum {M L : ℕ} (dw : Fin L → Fin (2 * M + 1)) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      if hk : k < L then walkSum dw k + ((dw ⟨k, hk⟩).val : ℤ) - (M : ℤ)
      else walkSum dw k

theorem walkSum_zero {M L : ℕ} (dw : Fin L → Fin (2 * M + 1)) :
    walkSum dw 0 = 0 := rfl

theorem walkSum_succ_of_lt {M L : ℕ} (dw : Fin L → Fin (2 * M + 1)) {k : ℕ} (hk : k < L) :
    walkSum dw (k + 1) = walkSum dw k + ((dw ⟨k, hk⟩).val : ℤ) - (M : ℤ) := by
  simp [walkSum, hk]

/-- Existence of a finite walk of total weight `0` from `u` to `v` in a graph on `Fin N` whose
edge weights lie in `[-M, M]` (indexed by `Fin (2 * M + 1)` via `d ↦ d - M`). -/
@[expose] def HasZeroSumWalk {N M : ℕ} (edge : Fin N → Fin (2 * M + 1) → Fin N → Bool)
    (u v : Fin N) : Prop :=
  ∃ (L : ℕ) (ρ : Fin (L + 1) → Fin N) (dw : Fin L → Fin (2 * M + 1)),
    ρ 0 = u ∧ ρ (Fin.last L) = v ∧
    (∀ i : Fin L, edge (ρ i.castSucc) (dw i) (ρ i.succ) = true) ∧
    walkSum dw L = 0

/-- Explicit prefix-sum bound `(M + 1) * (2 * (M + 1) * N² + 1)` for shortest zero-sum walks. -/
@[expose] def zeroSumBound (N M : ℕ) : ℕ :=
  (M + 1) * (2 * (M + 1) * N * N + 1)

/-- One-step reachability expansion on a finite graph over `Fin K`. -/
@[expose] def finReachStep {K : ℕ} (step : Fin K → Fin K → Bool) (vis : Fin K → Bool) :
    Fin K → Bool :=
  fun y => vis y || (List.finRange K).any fun x => vis x && step x y

/-- Iterative `k`-step finite-graph reachability from `s`. -/
@[expose] def finReachIter {K : ℕ} (step : Fin K → Fin K → Bool) (s : Fin K) :
    ℕ → Fin K → Bool
  | 0 => fun x => decide (x = s)
  | k + 1 => finReachStep step (finReachIter step s k)

/-- Iterative finite-graph reachability from `s` in `K` steps. -/
@[expose] def finReachFrom {K : ℕ} (step : Fin K → Fin K → Bool) (s : Fin K) : Fin K → Bool :=
  finReachIter step s K

/-- Computable decision procedure for `HasZeroSumWalk edge u v` via bounded-sum reachability on
`Fin N × Fin (2 * B + 1)` where `B = zeroSumBound N M`. -/
@[expose] def zeroSumReachBool {N M : ℕ} (edge : Fin N → Fin (2 * M + 1) → Fin N → Bool)
    (u v : Fin N) : Bool :=
  let B := zeroSumBound N M
  let e : (Fin N × Fin (2 * B + 1)) ≃ Fin (N * (2 * B + 1)) := finProdFinEquiv
  let step : Fin (N * (2 * B + 1)) → Fin (N * (2 * B + 1)) → Bool := fun p q =>
    let (x, sx) := e.symm p
    let (y, sy) := e.symm q
    (List.finRange (2 * M + 1)).any fun d =>
      edge x d y && decide ((sy.val : ℤ) = (sx.val : ℤ) + (d.val : ℤ) - (M : ℤ))
  let zeroIdx : Fin (2 * B + 1) := ⟨B, by omega⟩
  finReachFrom step (e (u, zeroIdx)) (e (v, zeroIdx))

private theorem finReachStep_mono {K : ℕ} (step : Fin K → Fin K → Bool) (vis : Fin K → Bool)
    {x : Fin K} (hx : vis x = true) : finReachStep step vis x = true := by
  simp [finReachStep, hx]

private theorem finReachFrom_iff_reflTransGen {K : ℕ} (step : Fin K → Fin K → Bool)
    (s t : Fin K) :
    finReachFrom step s t = true ↔
      Relation.ReflTransGen (fun x y => step x y = true) s t := by
  have hsound : ∀ k y, finReachIter step s k y = true →
      Relation.ReflTransGen (fun x z => step x z = true) s y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [finReachIter, decide_eq_true_eq] at hy
      subst hy; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro y hy
      simp only [finReachIter, finReachStep, Bool.or_eq_true, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true] at hy
      rcases hy with hprev | ⟨x, hx, hxy⟩
      · exact ih y hprev
      · exact Relation.ReflTransGen.tail (ih x hx) hxy
  have hR_le : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ y,
      finReachIter step s k₁ y = true → finReachIter step s k₂ y = true := by
    intro k₁ k₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => intro y hy; exact hy
    | succ d ih =>
      intro y hy
      exact finReachStep_mono step _ (ih y hy)
  have hstep_R : ∀ k x y, finReachIter step s k x = true → step x y = true →
      finReachIter step s (k + 1) y = true := by
    intro k x y hx hxy
    simp only [finReachIter, finReachStep, Bool.or_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true]
    exact Or.inr ⟨x, hx, hxy⟩
  have hcomp_len : ∀ (L : ℕ) (ρ : Fin (L + 1) → Fin K),
      ρ 0 = s → (∀ i : Fin L, step (ρ i.castSucc) (ρ i.succ) = true) →
      ∃ L' ≤ K, ∃ ρ' : Fin (L' + 1) → Fin K,
        ρ' 0 = s ∧ ρ' (Fin.last L') = ρ (Fin.last L) ∧
        ∀ i : Fin L', step (ρ' i.castSucc) (ρ' i.succ) = true := by
    classical
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro ρ h0 hst
      by_cases hle : L ≤ K
      · exact ⟨L, hle, ρ, h0, rfl, hst⟩
      · have hcard : Fintype.card (Fin K) < Fintype.card (Fin (L + 1)) := by
          simp; omega
        obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt ρ hcard
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hne.symm hij.symm (by omega)
        let L₁ := i.val + (L - j.val)
        have hL₁_lt : L₁ < L := by omega
        let ρ₁ : Fin (L₁ + 1) → Fin K := fun m =>
          if h : m.val ≤ i.val then ρ ⟨m.val, by omega⟩
          else ρ ⟨j.val + (m.val - i.val), by omega⟩
        have h0₁ : ρ₁ 0 = s := by simp [ρ₁, h0]
        have hlast₁ : ρ₁ (Fin.last L₁) = ρ (Fin.last L) := by
          simp only [ρ₁, Fin.val_last]
          split_ifs with h
          · have hjeq : j.val = L := by omega
            have hieq : i.val = L₁ := by omega
            have h1 : (⟨L₁, by omega⟩ : Fin (L + 1)) = i := Fin.ext (by simp [L₁]; omega)
            have h2 : (⟨j.val, j.isLt⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hjeq
            rw [h1, hij, ← h2]
          · congr 1; apply Fin.ext; simp only [L₁, Fin.val_last]; omega
        have hst₁ : ∀ m : Fin L₁, step (ρ₁ m.castSucc) (ρ₁ m.succ) = true := by
          intro m
          by_cases hm : m.val < i.val
          · have h1 : m.val ≤ i.val := by omega
            have h2 : m.val + 1 ≤ i.val := by omega
            simp only [ρ₁, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
            exact hst ⟨m.val, by omega⟩
          · by_cases hmeq : m.val = i.val
            · have h1 : m.val ≤ i.val := by omega
              have h2 : ¬ m.val + 1 ≤ i.val := by omega
              simp only [ρ₁, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
              have heq1 : (⟨m.val, by omega⟩ : Fin (L + 1)) = i := Fin.ext hmeq
              have heq2 : (⟨j.val + (m.val + 1 - i.val), by omega⟩ : Fin (L + 1)) =
                  (⟨j.val, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
              rw [heq1, hij, heq2]
              exact hst ⟨j.val, by omega⟩
            · have h1 : ¬ m.val ≤ i.val := by omega
              have h2 : ¬ m.val + 1 ≤ i.val := by omega
              simp only [ρ₁, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
              have heq1 : (⟨j.val + (m.val - i.val), by omega⟩ : Fin (L + 1)) =
                  (⟨j.val + (m.val - i.val), by omega⟩ : Fin L).castSucc := rfl
              have heq2 : (⟨j.val + (m.val + 1 - i.val), by omega⟩ : Fin (L + 1)) =
                  (⟨j.val + (m.val - i.val), by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
              rw [heq1, heq2]
              exact hst ⟨j.val + (m.val - i.val), by omega⟩
        obtain ⟨L', hL'K, ρ', h0', hlast', hst'⟩ := ih L₁ hL₁_lt ρ₁ h0₁ hst₁
        exact ⟨L', hL'K, ρ', h0', by rw [hlast', hlast₁], hst'⟩
  constructor
  · exact hsound K t
  · intro hrt
    have hwalk : ∀ y, Relation.ReflTransGen (fun x z => step x z = true) s y →
        ∃ (L : ℕ) (ρ : Fin (L + 1) → Fin K),
          ρ 0 = s ∧ ρ (Fin.last L) = y ∧
          ∀ i : Fin L, step (ρ i.castSucc) (ρ i.succ) = true := by
      intro y hy
      induction hy with
      | refl => exact ⟨0, fun _ => s, rfl, rfl, fun i => Fin.elim0 i⟩
      | @tail mid y' _ hstep ih =>
        obtain ⟨L, ρ, h0, hlast, hst⟩ := ih
        refine ⟨L + 1, fun i => if h : i.val ≤ L then ρ ⟨i.val, by omega⟩ else y',
          by simp [h0], by simp, fun i => ?_⟩
        by_cases hi : i.val < L
        · simp only [Fin.val_castSucc, Fin.val_succ, show i.val ≤ L by omega,
            show i.val + 1 ≤ L by omega, ↓reduceDIte]
          exact hst ⟨i.val, hi⟩
        · have hieq : i.val = L := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hieq, le_refl, ↓reduceDIte,
            Nat.not_succ_le_self]
          have : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
          rw [this, hlast]; exact hstep
    obtain ⟨L, ρ, h0, hlast, hst⟩ := hwalk t hrt
    obtain ⟨L', hL'K, ρ', h0', hlast', hst'⟩ := hcomp_len L ρ h0 hst
    have hR_all : ∀ k (hk : k ≤ L'), finReachIter step s k (ρ' ⟨k, by omega⟩) = true := by
      intro k
      induction k with
      | zero =>
        intro _
        have : (⟨0, by omega⟩ : Fin (L' + 1)) = 0 := rfl
        rw [this, h0']; simp [finReachIter]
      | succ k ih =>
        intro hk
        exact hstep_R k _ _ (ih (by omega)) (hst' ⟨k, by omega⟩)
    have hRL' := hR_all L' le_rfl
    have hcast : (⟨L', Nat.lt_succ_self L'⟩ : Fin (L' + 1)) = Fin.last L' := rfl
    rw [hcast, hlast', hlast] at hRL'
    exact hR_le L' K hL'K t hRL'

private theorem walkSum_step_bound {M L : ℕ} (dw : Fin L → Fin (2 * M + 1)) {k : ℕ} (hk : k < L) :
    -(M : ℤ) ≤ walkSum dw (k + 1) - walkSum dw k ∧
      walkSum dw (k + 1) - walkSum dw k ≤ (M : ℤ) := by
  simp only [walkSum, hk, ↓reduceDIte]
  have hlt := (dw ⟨k, hk⟩).isLt
  omega

private theorem walkSum_splice {M L a₁ a₂ b₂ b₁ : ℕ} (dw : Fin L → Fin (2 * M + 1))
    (ha : a₁ < a₂) (hab : a₂ ≤ b₂) (hb : b₂ < b₁) (hbL : b₁ ≤ L) :
    let L' := a₁ + (b₂ - a₂) + (L - b₁)
    let dw' : Fin L' → Fin (2 * M + 1) := fun i =>
      if h1 : i.val < a₁ then dw ⟨i.val, by omega⟩
      else if h2 : i.val < a₁ + (b₂ - a₂) then dw ⟨a₂ + (i.val - a₁), by omega⟩
      else dw ⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩
    walkSum dw' L' = walkSum dw a₁ + (walkSum dw b₂ - walkSum dw a₂) +
      (walkSum dw L - walkSum dw b₁) := by
  intro L' dw'
  have hseg1 : ∀ t ≤ a₁, walkSum dw' t = walkSum dw t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [walkSum, show t < L' by omega, show t < L by omega, ↓reduceDIte, dw',
        show t < a₁ by omega]
      rw [ih (by omega)]
  have hseg2 : ∀ t ≤ b₂ - a₂, walkSum dw' (a₁ + t) =
      walkSum dw a₁ + (walkSum dw (a₂ + t) - walkSum dw a₂) := by
    intro t
    induction t with
    | zero => intro _; simp [hseg1 a₁ le_rfl]
    | succ t ih =>
      intro ht
      have h1 : a₁ + (t + 1) = (a₁ + t) + 1 := by omega
      have h2 : a₂ + (t + 1) = (a₂ + t) + 1 := by omega
      rw [h1, h2]
      simp only [walkSum, show a₁ + t < L' by omega, show a₂ + t < L by omega, ↓reduceDIte, dw',
        show ¬ (a₁ + t < a₁) by omega, show a₁ + t < a₁ + (b₂ - a₂) by omega,
        Nat.add_sub_cancel_left]
      rw [ih (by omega)]
      omega
  have hseg3 : ∀ t ≤ L - b₁, walkSum dw' (a₁ + (b₂ - a₂) + t) =
      walkSum dw a₁ + (walkSum dw b₂ - walkSum dw a₂) + (walkSum dw (b₁ + t) - walkSum dw b₁) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hba : a₂ + (b₂ - a₂) = b₂ := by omega
      have := hseg2 (b₂ - a₂) le_rfl
      rw [hba] at this
      simpa using this
    | succ t ih =>
      intro ht
      have h1 : a₁ + (b₂ - a₂) + (t + 1) = (a₁ + (b₂ - a₂) + t) + 1 := by omega
      have h2 : b₁ + (t + 1) = (b₁ + t) + 1 := by omega
      rw [h1, h2]
      simp only [walkSum, show a₁ + (b₂ - a₂) + t < L' by omega, show b₁ + t < L by omega,
        ↓reduceDIte, dw', show ¬ (a₁ + (b₂ - a₂) + t < a₁) by omega,
        show ¬ (a₁ + (b₂ - a₂) + t < a₁ + (b₂ - a₂)) by omega, Nat.add_sub_cancel_left]
      rw [ih (by omega)]
      omega
  have htot : b₁ + (L - b₁) = L := by omega
  have := hseg3 (L - b₁) le_rfl
  rwa [htot] at this

private theorem exists_bounded_zeroSumWalk {N M : ℕ}
    (edge : Fin N → Fin (2 * M + 1) → Fin N → Bool) {u v : Fin N}
    (h : HasZeroSumWalk edge u v) :
    ∃ (L : ℕ) (ρ : Fin (L + 1) → Fin N) (dw : Fin L → Fin (2 * M + 1)),
      ρ 0 = u ∧ ρ (Fin.last L) = v ∧
      (∀ i : Fin L, edge (ρ i.castSucc) (dw i) (ρ i.succ) = true) ∧
      walkSum dw L = 0 ∧
      ∀ t ≤ L, -(zeroSumBound N M : ℤ) ≤ walkSum dw t ∧ walkSum dw t ≤ (zeroSumBound N M : ℤ) := by
  classical
  let P (L : ℕ) : Prop :=
    ∃ (ρ : Fin (L + 1) → Fin N) (dw : Fin L → Fin (2 * M + 1)),
      ρ 0 = u ∧ ρ (Fin.last L) = v ∧
      (∀ i : Fin L, edge (ρ i.castSucc) (dw i) (ρ i.succ) = true) ∧
      walkSum dw L = 0
  have hex : ∃ L, P L := h
  let L := Nat.find hex
  obtain ⟨ρ, dw, h0, hlast, hst, hsum⟩ := Nat.find_spec hex
  have hmin : ∀ L' < L, ¬ P L' := fun L' hlt => Nat.find_min hex hlt
  have hsgn_bound : ∀ (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∀ k ≤ L, sgn * walkSum dw k < (zeroSumBound N M : ℤ) := by
    intro sgn hsgn k hk
    by_contra hge
    push Not at hge
    set M₁ := M + 1
    set H := 2 * M₁ * N * N + 1
    have hB : (zeroSumBound N M : ℤ) = (M₁ : ℤ) * (H : ℤ) := by
      simp only [zeroSumBound, M₁, H]; push_cast; ring
    have hstep_sgn : ∀ t < L,
        -(M : ℤ) ≤ sgn * walkSum dw (t + 1) - sgn * walkSum dw t ∧
          sgn * walkSum dw (t + 1) - sgn * walkSum dw t ≤ (M : ℤ) := by
      intro t ht
      have ⟨hlo, hhi⟩ := walkSum_step_bound dw ht
      rcases hsgn with rfl | rfl <;> omega
    let thr (h : Fin H) : ℤ := ((h.val + 1 : ℕ) : ℤ) * (M₁ : ℤ)
    have hthr_pos : ∀ h : Fin H, 0 < thr h := fun h => by
      simp only [thr]; positivity
    have hthr_le : ∀ h : Fin H, thr h ≤ sgn * walkSum dw k := fun h => by
      have h1 : (h.val + 1 : ℤ) ≤ (H : ℤ) := by omega
      have h2 : thr h ≤ (H : ℤ) * (M₁ : ℤ) := by
        simp only [thr]; push_cast
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [hB] at hge; linarith
    let setA (h : Fin H) : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun i => sgn * walkSum dw i.val < thr h
    have hA_ne : ∀ h : Fin H, (setA h).Nonempty := fun h =>
      ⟨0, by simp [setA, walkSum, hthr_pos h]⟩
    let a (h : Fin H) : Fin (k + 1) := (setA h).max' (hA_ne h)
    have ha_lt_thr : ∀ h : Fin H, sgn * walkSum dw (a h).val < thr h := fun h => by
      have hm := Finset.max'_mem (setA h) (hA_ne h)
      simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have ha_lt_k : ∀ h : Fin H, (a h).val < k := fun h => by
      have hle : (a h).val ≤ k := by omega
      have hne : (a h).val ≠ k := by
        intro heq; have := ha_lt_thr h; rw [heq] at this; linarith [hthr_le h]
      omega
    have ha_ge : ∀ h : Fin H, thr h - (M₁ : ℤ) < sgn * walkSum dw (a h).val := fun h => by
      have hlt := ha_lt_k h
      let nxt : Fin (k + 1) := ⟨(a h).val + 1, by omega⟩
      have hnotmem : nxt ∉ setA h := by
        intro hmem
        have hle := Finset.le_max' (setA h) nxt hmem
        change (a h).val + 1 ≤ (a h).val at hle
        omega
      simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
      have ⟨_, hhi⟩ := hstep_sgn (a h).val (by omega)
      change thr h ≤ sgn * walkSum dw ((a h).val + 1) at hnotmem
      omega
    let setB (h : Fin H) : Finset (Fin (L + 1)) :=
      Finset.univ.filter fun j => k ≤ j.val ∧ sgn * walkSum dw j.val < thr h
    have hB_ne : ∀ h : Fin H, (setB h).Nonempty := fun h =>
      ⟨Fin.last L, by
        simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
        refine ⟨hk, ?_⟩
        change sgn * walkSum dw (Nat.find hex) < thr h
        rw [hsum, mul_zero]; exact hthr_pos h⟩
    let b (h : Fin H) : Fin (L + 1) := (setB h).min' (hB_ne h)
    have hb_spec : ∀ h : Fin H, k ≤ (b h).val ∧ sgn * walkSum dw (b h).val < thr h := fun h => by
      have hm := Finset.min'_mem (setB h) (hB_ne h)
      simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    have hb_gt_k : ∀ h : Fin H, k < (b h).val := fun h => by
      have ⟨hle, hlt⟩ := hb_spec h
      have hne : (b h).val ≠ k := by
        intro heq; rw [heq] at hlt; linarith [hthr_le h]
      omega
    have hb_ge : ∀ h : Fin H, thr h - (M₁ : ℤ) < sgn * walkSum dw (b h).val := fun h => by
      have hgt := hb_gt_k h
      let prv : Fin (L + 1) := ⟨(b h).val - 1, by omega⟩
      have hnotmem : prv ∉ setB h := by
        intro hmem
        have hle := Finset.min'_le (setB h) prv hmem
        change (b h).val ≤ (b h).val - 1 at hle
        omega
      simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnotmem
      have hprv_ge := hnotmem (by simp [prv]; omega)
      have ⟨hlo, _⟩ := hstep_sgn ((b h).val - 1) (by omega)
      have hsucc : (b h).val - 1 + 1 = (b h).val := by omega
      rw [hsucc] at hlo
      change thr h ≤ sgn * walkSum dw ((b h).val - 1) at hprv_ge
      omega
    let diffIdx (h : Fin H) : Fin (2 * M₁) :=
      ⟨Int.toNat (sgn * walkSum dw (a h).val - sgn * walkSum dw (b h).val + (M₁ : ℤ)), by
        have h1 := ha_lt_thr h; have h2 := ha_ge h
        have h3 := hb_spec h |>.2; have h4 := hb_ge h
        omega⟩
    let φ : Fin H → Fin N × Fin N × Fin (2 * M₁) := fun h =>
      (ρ ⟨(a h).val, by omega⟩, ρ (b h), diffIdx h)
    have hcard : Fintype.card (Fin N × Fin N × Fin (2 * M₁)) < Fintype.card (Fin H) := by
      simp only [Fintype.card_prod, Fintype.card_fin, H]
      have : N * (N * (2 * M₁)) = 2 * M₁ * N * N := by ring
      omega
    obtain ⟨h₁, h₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
    wlog hlt12 : h₁.val < h₂.val generalizing h₁ h₂
    · exact this h₂ h₁ hne.symm hφeq.symm (by omega)
    have hρa : ρ ⟨(a h₁).val, by omega⟩ = ρ ⟨(a h₂).val, by omega⟩ := congrArg Prod.fst hφeq
    have hρb : ρ (b h₁) = ρ (b h₂) := congrArg (fun p => p.2.1) hφeq
    have hdiff_eq : diffIdx h₁ = diffIdx h₂ := congrArg (fun p => p.2.2) hφeq
    have hsum_eq : walkSum dw (a h₁).val - walkSum dw (b h₁).val =
        walkSum dw (a h₂).val - walkSum dw (b h₂).val := by
      have hv := congrArg Fin.val hdiff_eq
      simp only [diffIdx] at hv
      have hpos1 : 0 ≤ sgn * walkSum dw (a h₁).val - sgn * walkSum dw (b h₁).val + (M₁ : ℤ) := by
        linarith [ha_ge h₁, (hb_spec h₁).2]
      have hpos2 : 0 ≤ sgn * walkSum dw (a h₂).val - sgn * walkSum dw (b h₂).val + (M₁ : ℤ) := by
        linarith [ha_ge h₂, (hb_spec h₂).2]
      have hz : sgn * walkSum dw (a h₁).val - sgn * walkSum dw (b h₁).val =
          sgn * walkSum dw (a h₂).val - sgn * walkSum dw (b h₂).val := by omega
      rcases hsgn with rfl | rfl <;> omega
    have hthr12 : thr h₁ ≤ thr h₂ - (M₁ : ℤ) := by
      simp only [thr]
      have : (h₁.val + 1 : ℤ) ≤ (h₂.val : ℤ) := by omega
      push_cast; nlinarith
    have ha12 : (a h₁).val < (a h₂).val := by
      have hmem : a h₁ ∈ setA h₂ := by
        simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]
        linarith [ha_lt_thr h₁, hthr12]
      have hle := Finset.le_max' (setA h₂) (a h₁) hmem
      have hne_a : (a h₁).val ≠ (a h₂).val := by
        intro heq
        have h1 := ha_lt_thr h₁; have h2 := ha_ge h₂
        rw [heq] at h1; linarith
      change (a h₁).val ≤ (a h₂).val at hle
      omega
    have hb21 : (b h₂).val < (b h₁).val := by
      have hmem : b h₁ ∈ setB h₂ := by
        simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hb_spec h₁).1, by linarith [(hb_spec h₁).2, hthr12]⟩
      have hle := Finset.min'_le (setB h₂) (b h₁) hmem
      have hne_b : (b h₂).val ≠ (b h₁).val := by
        intro heq
        have h1 := (hb_spec h₁).2; have h2 := hb_ge h₂
        rw [heq] at h2; linarith
      change (b h₂).val ≤ (b h₁).val at hle
      omega
    have hab_lt : (a h₂).val < (b h₂).val := by
      have := ha_lt_k h₂; have := hb_gt_k h₂; omega
    have hab : (a h₂).val ≤ (b h₂).val := Nat.le_of_lt hab_lt
    have hbL : (b h₁).val ≤ L := by omega
    let a₁ := (a h₁).val
    let a₂ := (a h₂).val
    let b₂ := (b h₂).val
    let b₁ := (b h₁).val
    let L' := a₁ + (b₂ - a₂) + (L - b₁)
    have hL'lt : L' < L := by omega
    let ρ' : Fin (L' + 1) → Fin N := fun i =>
      if h1 : i.val ≤ a₁ then ρ ⟨i.val, by omega⟩
      else if h2 : i.val ≤ a₁ + (b₂ - a₂) then ρ ⟨a₂ + (i.val - a₁), by omega⟩
      else ρ ⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩
    let dw' : Fin L' → Fin (2 * M + 1) := fun i =>
      if h1 : i.val < a₁ then dw ⟨i.val, by omega⟩
      else if h2 : i.val < a₁ + (b₂ - a₂) then dw ⟨a₂ + (i.val - a₁), by omega⟩
      else dw ⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩
    have hP' : P L' := by
      refine ⟨ρ', dw', by simp [ρ', h0], ?_, fun i => ?_, ?_⟩
      · simp only [ρ', Fin.val_last]
        split_ifs with h1 h2
        · have : 0 < b₂ - a₂ := by omega
          omega
        · have hb1L : b₁ = L := by omega
          have heq : (⟨a₂ + (L' - a₁), by omega⟩ : Fin (L + 1)) = b h₂ :=
            Fin.ext (by simp [L', b₂]; omega)
          rw [heq, ← hρb]
          have hb1_last : b h₁ = Fin.last L := Fin.ext hb1L
          rw [hb1_last, hlast]
        · have heq : (⟨b₁ + (L' - (a₁ + (b₂ - a₂))), by omega⟩ : Fin (L + 1)) = Fin.last L :=
            Fin.ext (by simp [L']; omega)
          rw [heq, hlast]
      · by_cases hi1 : i.val < a₁
        · simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi1, show i.val ≤ a₁ by omega,
            show i.val + 1 ≤ a₁ by omega, ↓reduceDIte]
          exact hst ⟨i.val, by omega⟩
        · by_cases hi2 : i.val < a₁ + (b₂ - a₂)
          · by_cases hi_eq : i.val = a₁
            · simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi1, hi2,
                show i.val ≤ a₁ by omega, show ¬ (i.val + 1 ≤ a₁) by omega,
                show i.val + 1 ≤ a₁ + (b₂ - a₂) by omega, ↓reduceDIte]
              have hsrc : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨a₁, by omega⟩ := Fin.ext hi_eq
              have hdst : (⟨a₂ + (i.val + 1 - a₁), by omega⟩ : Fin (L + 1)) =
                  (⟨a₂, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
              have hdw_eq : (⟨a₂ + (i.val - a₁), by omega⟩ : Fin L) = ⟨a₂, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hsrc, hρa, hdst, hdw_eq]
              exact hst ⟨a₂, by omega⟩
            · simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi1, hi2,
                show ¬ (i.val ≤ a₁) by omega, show ¬ (i.val + 1 ≤ a₁) by omega,
                show i.val ≤ a₁ + (b₂ - a₂) by omega, show i.val + 1 ≤ a₁ + (b₂ - a₂) by omega,
                ↓reduceDIte]
              have hdst : (⟨a₂ + (i.val + 1 - a₁), by omega⟩ : Fin (L + 1)) =
                  (⟨a₂ + (i.val - a₁), by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
              rw [hdst]
              exact hst ⟨a₂ + (i.val - a₁), by omega⟩
          · by_cases hi_eq : i.val = a₁ + (b₂ - a₂)
            · have hpos_seg : 0 < b₂ - a₂ := by omega
              simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi1, hi2,
                show ¬ (i.val ≤ a₁) by omega, show ¬ (i.val + 1 ≤ a₁) by omega,
                show i.val ≤ a₁ + (b₂ - a₂) by omega,
                show ¬ (i.val + 1 ≤ a₁ + (b₂ - a₂)) by omega, ↓reduceDIte]
              have hsrc : (⟨a₂ + (i.val - a₁), by omega⟩ : Fin (L + 1)) = b h₂ :=
                Fin.ext (by simp; omega)
              have hdst : (⟨b₁ + (i.val + 1 - (a₁ + (b₂ - a₂))), by omega⟩ : Fin (L + 1)) =
                  (⟨b₁, by omega⟩ : Fin L).succ := Fin.ext (by simp; omega)
              have hdw_eq : (⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩ : Fin L) =
                  ⟨b₁, by omega⟩ := Fin.ext (by simp; omega)
              rw [hsrc, ← hρb, hdst, hdw_eq]
              exact hst ⟨b₁, by omega⟩
            · simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi1, hi2,
                show ¬ (i.val ≤ a₁) by omega, show ¬ (i.val + 1 ≤ a₁) by omega,
                show ¬ (i.val ≤ a₁ + (b₂ - a₂)) by omega,
                show ¬ (i.val + 1 ≤ a₁ + (b₂ - a₂)) by omega, ↓reduceDIte]
              have hdst : (⟨b₁ + (i.val + 1 - (a₁ + (b₂ - a₂))), by omega⟩ : Fin (L + 1)) =
                  (⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩ : Fin L).succ :=
                Fin.ext (by simp; omega)
              rw [hdst]
              exact hst ⟨b₁ + (i.val - (a₁ + (b₂ - a₂))), by omega⟩
      · have hs := walkSum_splice dw ha12 hab hb21 hbL
        dsimp only at hs
        rw [hs, hsum]; omega
    exact hmin L' hL'lt hP'
  refine ⟨L, ρ, dw, h0, hlast, hst, hsum, fun t ht => ?_⟩
  have hpos := hsgn_bound 1 (Or.inl rfl) t ht
  have hneg := hsgn_bound (-1) (Or.inr rfl) t ht
  omega

/-- Exact soundness and completeness of `zeroSumReachBool`. -/
theorem zeroSumReachBool_iff {N M : ℕ} (edge : Fin N → Fin (2 * M + 1) → Fin N → Bool)
    (u v : Fin N) :
    zeroSumReachBool edge u v = true ↔ HasZeroSumWalk edge u v := by
  let B := zeroSumBound N M
  let e : (Fin N × Fin (2 * B + 1)) ≃ Fin (N * (2 * B + 1)) := finProdFinEquiv
  let step : Fin (N * (2 * B + 1)) → Fin (N * (2 * B + 1)) → Bool := fun p q =>
    let (x, sx) := e.symm p
    let (y, sy) := e.symm q
    (List.finRange (2 * M + 1)).any fun d =>
      edge x d y && decide ((sy.val : ℤ) = (sx.val : ℤ) + (d.val : ℤ) - (M : ℤ))
  let zeroIdx : Fin (2 * B + 1) := ⟨B, by omega⟩
  change finReachFrom step (e (u, zeroIdx)) (e (v, zeroIdx)) = true ↔ _
  rw [finReachFrom_iff_reflTransGen]
  constructor
  · intro hrt
    have hgen : ∀ q, Relation.ReflTransGen (fun p₁ p₂ => step p₁ p₂ = true) (e (u, zeroIdx)) q →
        ∃ (L : ℕ) (ρ : Fin (L + 1) → Fin N) (dw : Fin L → Fin (2 * M + 1)),
          ρ 0 = u ∧ ρ (Fin.last L) = (e.symm q).1 ∧
          (∀ i : Fin L, edge (ρ i.castSucc) (dw i) (ρ i.succ) = true) ∧
          walkSum dw L = ((e.symm q).2.val : ℤ) - (B : ℤ) := by
      intro q hq
      induction hq with
      | refl =>
        refine ⟨0, fun _ => u, fun i => Fin.elim0 i, rfl, ?_, fun i => Fin.elim0 i, ?_⟩
        · simp [zeroIdx]
        · simp [walkSum, zeroIdx]
      | @tail mid q' _ hstep ih =>
        obtain ⟨L, ρ, dw, h0, hlast, hst, hsum⟩ := ih
        simp only [step, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq] at hstep
        obtain ⟨d, hed, hval⟩ := hstep
        let ρ' : Fin (L + 1 + 1) → Fin N := fun i =>
          if h : i.val ≤ L then ρ ⟨i.val, by omega⟩ else (e.symm q').1
        let dw' : Fin (L + 1) → Fin (2 * M + 1) := fun i =>
          if h : i.val < L then dw ⟨i.val, h⟩ else d
        have hws_pre : ∀ k ≤ L, walkSum dw' k = walkSum dw k := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            simp only [walkSum, show k < L + 1 by omega, show k < L by omega, ↓reduceDIte, dw']
            rw [ihk (by omega)]
        refine ⟨L + 1, ρ', dw', by simp [ρ', h0], by simp [ρ'], fun i => ?_, ?_⟩
        · by_cases hi : i.val < L
          · simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hi, show i.val ≤ L by omega,
              show i.val + 1 ≤ L by omega, ↓reduceDIte]
            exact hst ⟨i.val, hi⟩
          · have hieq : i.val = L := by omega
            simp only [ρ', dw', Fin.val_castSucc, Fin.val_succ, hieq, le_refl, lt_irrefl,
              ↓reduceDIte, Nat.not_succ_le_self]
            have : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
            rw [this, hlast]; exact hed
        · simp only [walkSum, Nat.lt_succ_self, ↓reduceDIte, dw', lt_irrefl]
          rw [hws_pre L le_rfl, hsum]
          omega
    obtain ⟨L, ρ, dw, h0, hlast, hst, hsum⟩ := hgen (e (v, zeroIdx)) hrt
    simp only [Equiv.symm_apply_apply, zeroIdx, sub_self] at hlast hsum
    exact ⟨L, ρ, dw, h0, hlast, hst, hsum⟩
  · intro hz
    obtain ⟨L, ρ, dw, h0, hlast, hst, hsum, hbd⟩ := exists_bounded_zeroSumWalk edge hz
    let idx (k : ℕ) (hk : k ≤ L) : Fin (2 * B + 1) :=
      ⟨Int.toNat (walkSum dw k + (B : ℤ)), by
        have ⟨hlo, hhi⟩ := hbd k hk
        omega⟩
    have hreach : ∀ k (hk : k ≤ L),
        Relation.ReflTransGen (fun p₁ p₂ => step p₁ p₂ = true) (e (u, zeroIdx))
          (e (ρ ⟨k, by omega⟩, idx k hk)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
        have h2 : idx 0 hk = zeroIdx := Fin.ext (by simp [idx, zeroIdx, walkSum])
        rw [h1, h0, h2]
      | succ k ih =>
        intro hk
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        simp only [step, Equiv.symm_apply_apply, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨dw ⟨k, by omega⟩, hst ⟨k, by omega⟩, ?_⟩
        have ⟨hlo1, hhi1⟩ := hbd k (by omega)
        have ⟨hlo2, hhi2⟩ := hbd (k + 1) hk
        have hws : walkSum dw (k + 1) = walkSum dw k + ((dw ⟨k, by omega⟩).val : ℤ) - (M : ℤ) := by
          simp only [walkSum, show k < L by omega, ↓reduceDIte]
        simp only [idx]
        omega
    have hfin := hreach L le_rfl
    have h1 : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    have h2 : idx L le_rfl = zeroIdx := Fin.ext (by simp [idx, zeroIdx, hsum])
    rwa [h1, hlast, h2] at hfin

/-- Computable decidability of zero-sum reachability in a finite ℤ-weighted directed graph. -/
instance decidableHasZeroSumWalk {N M : ℕ} (edge : Fin N → Fin (2 * M + 1) → Fin N → Bool)
    (u v : Fin N) : Decidable (HasZeroSumWalk edge u v) :=
  decidable_of_iff (zeroSumReachBool edge u v = true) (zeroSumReachBool_iff edge u v)

/-! ### Computable Büchi Complement and `FinNBA` Language Equality -/

/-- Explicit computable equivalence for `KVState n`. -/
@[expose] def kvStateEquiv (n : ℕ) :
    KVState n ≃ Fin (2 ^ n * 2 ^ n * (2 * n + 1) ^ n) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((((finFunBoolEquiv n).prodCongr (finFunBoolEquiv n) |>.trans finProdFinEquiv).prodCongr
      (finFunFinEquiv (2 * n + 1) n)).trans finProdFinEquiv)

/-- Computable Kupferman–Vardi Büchi complement automaton for `B : FinNBA a`. -/
@[expose] def kvComplComp {a : ℕ} (B : FinNBA a) : FinNBA a :=
  FinNBA.ofEquiv (kvStateEquiv B.numStates) (kvInit B) (kvStep B) (kvAccept B)

theorem kvComplComp_lang {a : ℕ} (B : FinNBA a) : (kvComplComp B).lang = (B.lang)ᶜ := by
  rw [← kvCompl_lang B]
  ext w
  change (kvComplComp B).Accepts w ↔ (kvCompl B).Accepts w
  rw [kvComplComp, FinNBA.accepts_ofEquiv, kvCompl_accepts_iff]

/-- Computable language equality check for two `FinNBA`s via complementation, intersection, and
emptiness testing. -/
@[expose] def FinNBA.langEqBool {a : ℕ} (B₁ B₂ : FinNBA a) : Bool :=
  (B₁.inter (kvComplComp B₂)).isEmptyBool && (B₂.inter (kvComplComp B₁)).isEmptyBool

theorem FinNBA.langEqBool_iff {a : ℕ} (B₁ B₂ : FinNBA a) :
    B₁.langEqBool B₂ = true ↔ B₁.lang = B₂.lang := by
  simp only [FinNBA.langEqBool, Bool.and_eq_true, FinNBA.isEmptyBool_iff, FinNBA.inter_lang,
    kvComplComp_lang]
  constructor
  · rintro ⟨h1, h2⟩
    ext w
    constructor
    · intro hw
      by_contra hnw
      have : w ∈ B₁.lang ∩ (B₂.lang)ᶜ := ⟨hw, hnw⟩
      rw [h1] at this; exact this
    · intro hw
      by_contra hnw
      have : w ∈ B₂.lang ∩ (B₁.lang)ᶜ := ⟨hw, hnw⟩
      rw [h2] at this; exact this
  · intro heq
    rw [heq]; simp

/-- Computable decidability of ω-language equality for concrete `FinNBA`s. -/
instance FinNBA.decidableLangEq {a : ℕ} (B₁ B₂ : FinNBA a) : Decidable (B₁.lang = B₂.lang) :=
  decidable_of_iff (B₁.langEqBool B₂ = true) (FinNBA.langEqBool_iff B₁ B₂)

end

end Papers.arxiv_1910_09072
