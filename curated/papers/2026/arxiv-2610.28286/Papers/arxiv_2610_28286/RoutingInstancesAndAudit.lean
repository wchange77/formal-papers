module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Ilin, Peter Richtárik, "Local Work,
   Global Progress: A Convergence Theory of AI Agent Collaboration", arXiv:2610.28286 (v1),
   https://arxiv.org/abs/2610.28286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28286.RoutingModel
public import Papers.arxiv_2610_28286.PairwiseConflicts
public import Papers.arxiv_2610_28286.Convergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing Map Instances, Block DP Audit, Divisors, and Recorded Bounds

Formalizes the concrete Map 1 (`F* = 144`), Map 2 (`F* = 147`), and two-floor (`F* = 291`)
routing instances, the safety threshold, the CBS soft-optimum certificate and DP block relaxation
sandwich, the active-color divisor `min {κ, |I^k|}`, singleton-color `realizedColors` identity,
and the recorded trajectory-wise bounds (`sec:main-routing`, `appendices/routing-task.tex`,
`appendices/routing-references.tex`, `appendices/routing-results.tex`) of Ilin and Richtárik,
*"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*
(`arXiv:2610.28286v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `map1_loss_ge_144`, `map1_opt_attained`, `map1_allWaiting_loss`: Map 1 optimality (`144`) and
  all-waiting loss (`1476`).
- `map2_loss_ge_147`, `map2_opt_attained`, `map2_allWaiting_loss`: Map 2 optimality (`147`) and
  all-waiting loss (`1479`).
- `safe_of_loss_lt_opt_add_100`: safety and full arrival below `F* + 100`.
- `routing_soft_opt_cert`, `routing_dp_sandwich`: CBS soft-optimum certificate and DP relaxation
  sandwich (`eq:routing-reference-sandwich`).
- `twoFloorLoss`, `twoFloor_bounds_and_optimum`, `depGraph_twoFloor_colorable_3`: two-floor loss
  (`291` vs. `2955`) and `3`-colorability of two disjoint triangles.
- `activeColorDivisor`, `merge_gain_ge_div_activeColorDivisor`,
  `effectiveColors_le_activeColorDivisor`, `bestColorMerge_gain_eq_max_of_injective`,
  `realizedColors_bestColorMerge_of_injective`: active-color divisor `min {κ, |I^k|}` and
  singleton-color gain identities (`appendices/routing-results.tex`, line 276).
- `recorded_max_block_rate`, `recorded_step_bound_activeColorDivisor`,
  `recorded_step_bound_effectiveColors`, `recorded_step_bound_realizedColors`,
  `twoFloor_perFloor_divisor_step_bound`: sharper single-step and per-divisor recorded bounds.
- `meanEnvelope`, `meanEnvelope_le`, `mean_held_trajectory_le`, `parallel_time_le_sequential`:
  cross-seed mean envelope, held average trajectory bound, and parallel vs. sequential timing.

## Source correspondence

- `sec:main-routing`, `tables/routing-assignments.tex`, `appendices/routing-task.tex`
- `appendices/routing-references.tex` (lines 111–117)
- `appendices/routing-results.tex` (lines 55–58, 110–115, 226–312)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28286

/-! ### 1. Map 1 & Map 2 Instances and Optimality Certificates -/

section MapInstances

private def traceListAux : ℕ → Coord → List MoveCmd → List Coord
  | 0, _, _ => []
  | n + 1, p, cmds => p :: match cmds with
    | [] => traceListAux n p []
    | c :: cs => match stepCoord p c with
      | some q => traceListAux n q cs
      | none => traceListAux n p []

private lemma traceListAux_len (n : ℕ) (p : Coord) (cmds : List MoveCmd) :
    (traceListAux n p cmds).length = n := by
  induction n generalizing p cmds with
  | zero => rfl
  | succ n ih =>
    cases cmds with
    | nil => simp [traceListAux, ih]
    | cons c cs => dsimp only [traceListAux]; cases stepCoord p c <;> simp [ih]

private lemma traceListAux_getElem (n : ℕ) (p : Coord) (cmds : List MoveCmd) {t : ℕ}
    (ht : t < n) :
    (traceListAux n p cmds)[t]'(by rw [traceListAux_len]; exact ht) = evalRouteNat p cmds t := by
  induction n generalizing p cmds t with
  | zero => omega
  | succ n ih => cases t with
    | zero => cases cmds <;> rfl
    | succ t => cases cmds with
      | nil =>
        have h1 := ih p [] (Nat.lt_of_succ_lt_succ ht)
        have h2 : evalRouteNat p [] t = p := by cases t <;> rfl
        exact h1.trans h2
      | cons c cs =>
        have hlt := Nat.lt_of_succ_lt_succ ht
        have hget : ∀ {l₁ l₂ : List Coord} (h : l₁ = l₂) {h₁ : t + 1 < l₁.length}
            {h₂ : t + 1 < l₂.length}, l₁[t + 1]'h₁ = l₂[t + 1]'h₂ := by
          rintro l _ rfl _ _; rfl
        rcases Option.eq_none_or_eq_some (stepCoord p c) with hsc | ⟨q, hsc⟩
        · have heq : traceListAux (n + 1) p (c :: cs) = p :: traceListAux n p [] := by
            simp only [traceListAux, hsc]
          rw [hget heq (h₂ := by rw [List.length_cons, traceListAux_len]; omega),
            List.getElem_cons_succ]
          have hev : evalRouteNat p (c :: cs) (t + 1) = p := by rw [evalRouteNat_succ_cons, hsc]
          rw [hev]; exact (ih p [] hlt).trans (by cases t <;> rfl)
        · have heq : traceListAux (n + 1) p (c :: cs) = p :: traceListAux n q cs := by
            simp only [traceListAux, hsc]
          rw [hget heq (h₂ := by rw [List.length_cons, traceListAux_len]; omega),
            List.getElem_cons_succ]
          have hev : evalRouteNat p (c :: cs) (t + 1) = evalRouteNat q cs t := by
            rw [evalRouteNat_succ_cons, hsc]
          rw [hev]; exact ih q cs hlt

private def noConfPair : List Coord → List Coord → Bool
  | [a], [b] => a != b
  | a₁ :: a₂ :: as, b₁ :: b₂ :: bs =>
    a₁ != b₁ && !(a₁ == b₂ && b₁ == a₂) && noConfPair (a₂ :: as) (b₂ :: bs)
  | _, _ => true

private lemma noConfPair_sound : ∀ (l₁ l₂ : List Coord),
    l₁.length = l₂.length → noConfPair l₁ l₂ = true →
    (∀ t (ht₁ : t < l₁.length) (ht₂ : t < l₂.length), l₁[t] ≠ l₂[t]) ∧
    (∀ t (ht₁ : t + 1 < l₁.length) (ht₂ : t + 1 < l₂.length),
      ¬ (l₁[t] = l₂[t + 1] ∧ l₂[t] = l₁[t + 1] ∧ l₁[t] ≠ l₂[t]))
  | [], [], _, _ => ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | [a], [b], _, h => by
    simp only [noConfPair, bne_iff_ne] at h
    exact ⟨fun t ht₁ _ ↦ by cases t with | zero => exact h | succ _ => simp at ht₁,
      fun _ h1 ↦ by simp at h1⟩
  | a₁ :: a₂ :: as, b₁ :: b₂ :: bs, hlen, h => by
    simp only [noConfPair, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      Bool.and_eq_false_eq_eq_false_or_eq_false, beq_eq_false_iff_ne] at h
    have ih := noConfPair_sound (a₂ :: as) (b₂ :: bs) (by simpa using hlen) h.2
    refine ⟨fun t ht₁ ht₂ ↦ ?_, fun t ht₁ ht₂ ↦ ?_⟩
    · cases t with
      | zero => exact h.1.1
      | succ t => exact ih.1 t (Nat.lt_of_succ_lt_succ ht₁) (Nat.lt_of_succ_lt_succ ht₂)
    · cases t with
      | zero => rintro ⟨h1, h2, _⟩; rcases h.1.2 with h1' | h2' <;> contradiction
      | succ t => exact ih.2 t (Nat.lt_of_succ_lt_succ ht₁) (Nat.lt_of_succ_lt_succ ht₂)
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _
  | [_], _ :: _ :: _, hlen, _ | _ :: _ :: _, [_], hlen, _ => by simp at hlen

private def pairsNoConf : List (List Coord) → Bool
  | [] => true
  | l :: ls => ls.all (noConfPair l) && pairsNoConf ls

private lemma pairsNoConf_sound {l : List (List Coord)} (h : pairsNoConf l = true) :
    ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i < j → noConfPair l[i] l[j] = true := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    simp only [pairsNoConf, Bool.and_eq_true, List.all_eq_true] at h
    intro i j hi hj hij; cases i with
    | zero => cases j with
      | zero => omega
      | succ j => exact h.1 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i => cases j with
      | zero => omega
      | succ j =>
        exact ih h.2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

private lemma pairConflicts_eq_zero_of_traces {s₁ s₂ : Coord} {c₁ c₂ : List MoveCmd}
    (hc : noConfPair (traceListAux 49 s₁ c₁) (traceListAux 49 s₂ c₂) = true) :
    pairConflicts (routeTrace s₁ c₁) (routeTrace s₂ c₂) = 0 := by
  have hlen : (traceListAux 49 s₁ c₁).length = (traceListAux 49 s₂ c₂).length := by
    simp [traceListAux_len]
  have hs := noConfPair_sound _ _ hlen hc
  rw [pairConflicts_def, vertexConflicts_def, swapConflicts_def, Nat.add_eq_zero_iff]
  refine ⟨Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ heq ↦ ?_),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ hsw ↦ ?_)⟩
  · have h1 := traceListAux_getElem 49 s₁ c₁ t.2; have h2 := traceListAux_getElem 49 s₂ c₂ t.2
    exact hs.1 t.1 (by rw [traceListAux_len]; exact t.2) (by rw [traceListAux_len]; exact t.2)
      (by simpa [routeTrace_def, h1, h2] using heq)
  · have ht1 : t.1 + 1 < 49 := by omega
    have h0a := traceListAux_getElem 49 s₁ c₁ (Nat.lt_trans t.2 (by decide))
    have h1a := traceListAux_getElem 49 s₁ c₁ ht1
    have h0b := traceListAux_getElem 49 s₂ c₂ (Nat.lt_trans t.2 (by decide))
    have h1b := traceListAux_getElem 49 s₂ c₂ ht1
    exact hs.2 t.1 (by rw [traceListAux_len]; exact ht1) (by rw [traceListAux_len]; exact ht1)
      (by simpa [routeTrace_def, Fin.castSucc, Fin.succ, h0a, h1a, h0b, h1b] using hsw)

private lemma pairsNoConf_of_traces {starts : Fin 9 → Coord} {routes : Fin 9 → List MoveCmd}
    (h : pairsNoConf (List.ofFn fun i : Fin 9 ↦ traceListAux 49 (starts i) (routes i)) = true) :
    ∀ i j : Fin 9, i < j →
      pairConflicts (routeTrace (starts i) (routes i)) (routeTrace (starts j) (routes j)) = 0 :=
  fun i j hij ↦ by
    have hp := pairsNoConf_sound h i.1 j.1 (by simp [i.2]) (by simp [j.2]) hij
    simp only [List.getElem_ofFn] at hp
    exact pairConflicts_eq_zero_of_traces hp

private def pairConf (starts : Fin 9 → Coord) (p q : Fin 9 → List MoveCmd) (i j : Fin 9) : ℝ :=
  (pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (q j)) : ℝ)

/-- Map 1 walls `{5,6}×{4,5} ∪ {9,10}×{7,8} ∪ {5,6}×{10,11}` (`appendices/routing-task.tex`). -/
def map1Walls (p : Coord) : Bool :=
  ((p.1.1 == 5 || p.1.1 == 6) && (p.2.1 == 4 || p.2.1 == 5)) ||
  ((p.1.1 == 9 || p.1.1 == 10) && (p.2.1 == 7 || p.2.1 == 8)) ||
  ((p.1.1 == 5 || p.1.1 == 6) && (p.2.1 == 10 || p.2.1 == 11))

/-- Map 1 start coordinates (`tables/routing-assignments.tex`). -/
def map1Starts : Fin 9 → Coord
  | 0 => (2, 3) | 1 => (3, 1) | 2 => (2, 7) | 3 => (7, 1) | 4 => (2, 12)
  | 5 => (12, 1) | 6 => (13, 3) | 7 => (13, 7) | 8 => (13, 12)

/-- Map 1 goal coordinates (`tables/routing-assignments.tex`). -/
def map1Goals : Fin 9 → Coord
  | 0 => (13, 10) | 1 => (10, 14) | 2 => (13, 5) | 3 => (5, 14) | 4 => (13, 8)
  | 5 => (8, 14) | 6 => (2, 10) | 7 => (2, 5) | 8 => (2, 8)

/-- Map 1 agent ownership `{0,1,6} ↦ 0`, `{2,3,7} ↦ 1`, `{4,5,8} ↦ 2`. -/
def map1Owner : Fin 9 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 1 | 8 => 2

/-- Map 1 shortest legal grid distances `[18, 20, 13, 15, 15, 17, 18, 13, 15]`. -/
def map1Dist : Fin 9 → ℕ
  | 0 => 18 | 1 => 20 | 2 => 13 | 3 => 15 | 4 => 15 | 5 => 17 | 6 => 18 | 7 => 13 | 8 => 15

/-- Map 2 walls `{5..8}×{7} ∪ {12}×{6..9} ∪ {8..9}×{10} ∪ {3}×{11,12}`
(`appendices/routing-task.tex:17`, `figures/routing-maps.pdf`). -/
def map2Walls (p : Coord) : Bool :=
  (5 ≤ p.1.1 && p.1.1 ≤ 8 && p.2.1 == 7) || (p.1.1 == 12 && 6 ≤ p.2.1 && p.2.1 ≤ 9) ||
  ((p.1.1 == 8 || p.1.1 == 9) && p.2.1 == 10) || (p.1.1 == 3 && (p.2.1 == 11 || p.2.1 == 12))

/-- Map 2 start coordinates (`tables/routing-assignments.tex`). -/
def map2Starts : Fin 9 → Coord
  | 0 => (2, 1) | 1 => (1, 9) | 2 => (2, 4) | 3 => (6, 2) | 4 => (14, 1)
  | 5 => (12, 1) | 6 => (4, 13) | 7 => (8, 14) | 8 => (12, 14)

/-- Map 2 goal coordinates (`tables/routing-assignments.tex`). -/
def map2Goals : Fin 9 → Coord
  | 0 => (14, 12) | 1 => (13, 10) | 2 => (14, 5) | 3 => (5, 13) | 4 => (11, 13)
  | 5 => (6, 14) | 6 => (10, 2) | 7 => (9, 2) | 8 => (7, 1)

/-- Map 2 agent ownership `{0,1,2} ↦ 0`, `{3,4,5} ↦ 1`, `{6,7,8} ↦ 2`. -/
def map2Owner : Fin 9 → Fin 3
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 2

/-- Map 2 shortest legal grid distances `[23, 13, 13, 14, 15, 19, 17, 15, 18]`. -/
def map2Dist : Fin 9 → ℕ
  | 0 => 23 | 1 => 13 | 2 => 13 | 3 => 14 | 4 => 15 | 5 => 19 | 6 => 17 | 7 => 15 | 8 => 18

private def parseCmdChar : Char → MoveCmd
  | 'u' => .up | 'd' => .down | 'l' => .left | 'r' => .right | _ => .wait

private def parseCmds (s : String) : List MoveCmd := s.toList.map parseCmdChar

/-- CBS optimal collision-free route witness attaining `F* = 144` on Map 1. -/
def map1OptRoutes : Fin 9 → List MoveCmd
  | 0 => parseCmds "ddddddrrrrrdrrrrrr" | 1 => parseCmds "ddddddddddddrrrrrrdr"
  | 2 => parseCmds "urrrrrurrrrrr"      | 3 => parseCmds "dddddddddddddll"
  | 4 => parseCmds "rrrrruurrrururr"    | 5 => parseCmds "dddddddddddddllll"
  | 6 => parseCmds "ddddddllllllllldll" | 7 => parseCmds "ulllllllllull"
  | 8 => parseCmds "uuulllllullllll"

/-- CBS optimal collision-free route witness attaining `F* = 147` on Map 2. -/
def map2OptRoutes : Fin 9 → List MoveCmd
  | 0 => parseCmds "dddddddddrrddrrrrrrrrrr"
  | 1 => parseCmds "rrrrrrrrrdrrr"   | 2 => parseCmds "rrrrrrrrrrdrr"
  | 3 => parseCmds "ddddlldddddddr"  | 4 => parseCmds "ddddddddddddlll"
  | 5 => parseCmds "ddddlddldddddddllll"
  | 6 => parseCmds "uuuuurrrrruuuuuru" | 7 => parseCmds "uuurruuuluuuuuu"
  | 8 => parseCmds "uuuuluuuuuuuuullll"

private def map2Pot3 (p : Coord) : ℕ :=
  if p.2.1 ≤ 7 then
    min (absDiff p.1.1 4 + (7 - p.2.1) + 7) (absDiff p.1.1 9 + (7 - p.2.1) + 10)
  else manhDist (5, 13) p

private def map2Pot7 (p : Coord) : ℕ :=
  if p.2.1 < 7 then manhDist (9, 2) p
  else if p.2.1 < 10 then
    min (absDiff p.1.1 4 + (p.2.1 - 7) + 10) (absDiff p.1.1 9 + (p.2.1 - 7) + 5)
  else min (absDiff p.1.1 7 + (p.2.1 - 10) + 10) (absDiff p.1.1 10 + (p.2.1 - 10) + 9)

private lemma routingLoss_eq_of_zero_conf {walls : Coord → Bool} {starts goals : Fin 9 → Coord}
    {p : Fin 9 → List MoveCmd}
    (hzero : ∀ i j : Fin 9, i < j →
      pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (p j)) = 0) :
    routingLoss walls starts goals p =
      ∑ i : Fin 9, (deliveryCost walls (starts i) (goals i) (p i) : ℝ) := by
  rw [routingLoss_def]
  have hc : (∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
      (pairConflicts (routeTrace (starts i) (p i)) (routeTrace (starts j) (p j)) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero i j (Finset.mem_filter.mp hj).2, Nat.cast_zero]
  rw [hc, mul_zero, add_zero]

private lemma routingLoss_ge_of_dist {walls : Coord → Bool} {starts goals : Fin 9 → Coord}
    {dist : Fin 9 → ℕ} {x : Fin 9 → List MoveCmd}
    (hlb : ∀ i, dist i ≤ deliveryCost walls (starts i) (goals i) (x i)) :
    (∑ i : Fin 9, (dist i : ℝ)) ≤ routingLoss walls starts goals x := by
  rw [routingLoss_def]
  have hd : (∑ i : Fin 9, (dist i : ℝ)) ≤
      ∑ i : Fin 9, (deliveryCost walls (starts i) (goals i) (x i) : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hlb i)
  have hc : 0 ≤ 100 * ∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
      (pairConflicts (routeTrace (starts i) (x i)) (routeTrace (starts j) (x j)) : ℝ) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Nat.cast_nonneg _)
  linarith

private lemma routingLoss_allWaiting {walls : Coord → Bool} {starts goals : Fin 9 → Coord}
    (dist : Fin 9 → ℕ) {tot : ℕ} (hstarts : ∀ i j : Fin 9, i < j → starts i ≠ starts j)
    (hcost : ∀ i : Fin 9, gridDist walls (starts i) (goals i) = dist i)
    (hne : ∀ i : Fin 9, starts i ≠ goals i) (htot : (∑ i : Fin 9, (148 + dist i)) = tot) :
    routingLoss walls starts goals (fun _ ↦ []) = tot := by
  rw [routingLoss_eq_of_zero_conf (fun i j hij ↦ pairConflicts_nil_nil (hstarts i j hij))]
  exact_mod_cast (by simp_rw [fun i ↦ (deliveryCost_nil_of_ne walls (hne i)).trans
    (congrArg (148 + ·) (hcost i))]; exact htot)

private lemma deliveryCost_ge_manhDist {walls : Coord → Bool} {s g : Coord} {cmds : List MoveCmd}
    {d : ℕ} (heq : d = manhDist g s) (hs_le : manhDist g s ≤ 148)
    (hleg : isLegalRoute walls s g cmds = true) : d ≤ deliveryCost walls s g cmds :=
  heq ▸ deliveryCost_ge_of_potential (manhDist g) (manhDist_self _) hs_le
    (fun p c _ ↦ match hc : stepCoord p c with
      | some q => fun _ ↦ by simpa [hc] using manhDist_step_lipschitz g p c
      | none => trivial) hleg

/-- Individual shortest-distance lower bound for every legal Map 1 route. -/
theorem map1_route_arrival_ge {i : Fin 9} {cmds : List MoveCmd}
    (hleg : isLegalRoute map1Walls (map1Starts i) (map1Goals i) cmds = true) :
    map1Dist i ≤ deliveryCost map1Walls (map1Starts i) (map1Goals i) cmds :=
  deliveryCost_ge_manhDist (by fin_cases i <;> decide) (by fin_cases i <;> decide) hleg

/-- Global lower bound `144 ≤ routingLoss map1 x` for ALL legal 9-robot plans on Map 1. -/
theorem map1_loss_ge_144 {x : Fin 9 → List MoveCmd}
    (hleg : ∀ i : Fin 9, isLegalRoute map1Walls (map1Starts i) (map1Goals i) (x i) = true) :
    144 ≤ routingLoss map1Walls map1Starts map1Goals x := by
  simpa [show (∑ i : Fin 9, (map1Dist i : ℝ)) = 144 by norm_num [Fin.sum_univ_succ, map1Dist]]
    using routingLoss_ge_of_dist fun i ↦ map1_route_arrival_ge (hleg i)

/-- Optimality attainment on Map 1 (`F* = 144`): `map1OptRoutes` is legal, conflict-free,
delivers all 9 robots, and attains `routingLoss = 144`. -/
theorem map1_opt_attained :
    (∀ i : Fin 9, isLegalRoute map1Walls (map1Starts i) (map1Goals i) (map1OptRoutes i) = true) ∧
      (∀ i : Fin 9, (firstArrival (map1Goals i)
        (routeTrace (map1Starts i) (map1OptRoutes i))).isSome = true) ∧
      (∀ i j : Fin 9, i < j → pairConflicts (routeTrace (map1Starts i) (map1OptRoutes i))
        (routeTrace (map1Starts j) (map1OptRoutes j)) = 0) ∧
      routingLoss map1Walls map1Starts map1Goals map1OptRoutes = 144 := by
  have h1 : ∀ i : Fin 9,
      isLegalRoute map1Walls (map1Starts i) (map1Goals i) (map1OptRoutes i) = true := by
    decide +kernel
  have h3 := pairsNoConf_of_traces (by decide +kernel :
    pairsNoConf (List.ofFn fun i : Fin 9 ↦ traceListAux 49 (map1Starts i) (map1OptRoutes i)) =
      true)
  have hr : ∀ i : Fin 9,
      evalRouteNat (map1Starts i) (map1OptRoutes i) (map1Dist i) = map1Goals i := by
    decide +kernel
  have ha : ∀ i : Fin 9,
      (firstArrival (map1Goals i) (routeTrace (map1Starts i) (map1OptRoutes i))).isSome = true ∧
      deliveryCost map1Walls (map1Starts i) (map1Goals i) (map1OptRoutes i) = map1Dist i :=
    fun i ↦ arrived_at_le (by fin_cases i <;> decide) (map1_route_arrival_ge (h1 i)) (hr i)
  refine ⟨h1, fun i ↦ (ha i).1, h3, ?_⟩
  rw [routingLoss_eq_of_zero_conf h3]; simp_rw [fun i ↦ (ha i).2]
  norm_num [Fin.sum_univ_succ, map1Dist]

/-- All-waiting initial loss on Map 1 equals `1476` (`appendices/routing-task.tex:41`). -/
theorem map1_allWaiting_loss :
    routingLoss map1Walls map1Starts map1Goals (fun _ ↦ []) = 1476 :=
  routingLoss_allWaiting map1Dist (by decide) (fun i ↦ by fin_cases i <;> decide +kernel)
    (by decide) (by decide)

private lemma stepCoord_nat_step {p q : Coord} {c : MoveCmd} (hc : c ≠ .wait)
    (h : stepCoord p c = some q) :
    (p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
    (p.2.1 = q.2.1 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) := by
  cases c with
  | wait => exact absurd rfl hc
  | up =>
    rw [stepCoord_up] at h; split_ifs at h; cases h
    exact Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩
  | down => rw [stepCoord_down] at h; split_ifs at h; cases h; exact Or.inl ⟨rfl, Or.inl rfl⟩
  | left =>
    rw [stepCoord_left] at h; split_ifs at h; cases h
    exact Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩
  | right => rw [stepCoord_right] at h; split_ifs at h; cases h; exact Or.inr ⟨rfl, Or.inl rfl⟩

private lemma map2Walls_false_7 {p : Coord} (h : map2Walls p = false) (hy : p.2.1 = 7) :
    p.1.1 ≤ 4 ∨ 9 ≤ p.1.1 := by simp [map2Walls, hy] at h; omega

private lemma map2Walls_false_10 {p : Coord} (h : map2Walls p = false) (hy : p.2.1 = 10) :
    p.1.1 ≤ 7 ∨ 10 ≤ p.1.1 := by simp [map2Walls, hy] at h; omega

private lemma map2Pot3_lip : ∀ p : Coord, ∀ c : MoveCmd, map2Walls p = false →
    match stepCoord p c with
    | some q => map2Walls q = false → map2Pot3 p ≤ map2Pot3 q + 1 | none => True := by
  intro p c hp
  by_cases hwait : c = .wait
  · subst hwait; rw [stepCoord_wait]; exact fun _ ↦ Nat.le_succ _
  · cases hsc : stepCoord p c with
    | none => trivial
    | some q =>
      intro hq
      have hstep := stepCoord_nat_step hwait hsc
      have hw₁ : p.2.1 = 7 → p.1.1 ≤ 4 ∨ 9 ≤ p.1.1 := map2Walls_false_7 hp
      have hw₂ : q.2.1 = 7 → q.1.1 ≤ 4 ∨ 9 ≤ q.1.1 := map2Walls_false_7 hq
      dsimp only [map2Pot3]; simp only [manhDist_def]
      by_cases hy₁ : p.2.1 ≤ 7 <;> by_cases hy₂ : q.2.1 ≤ 7
      · simp only [hy₁, hy₂, ↓reduceIte, absDiff_def]
        rcases hstep with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [rw [hx]; rw [hy]] <;> split_ifs <;> omega
      · have hxy : p.2.1 = 7 ∧ q.2.1 = 8 ∧ p.1.1 = q.1.1 := by omega
        rcases hw₁ hxy.1 with hx | hx <;>
          (simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]; split_ifs <;> omega)
      · have hxy : p.2.1 = 8 ∧ q.2.1 = 7 ∧ p.1.1 = q.1.1 := by omega
        rcases hw₂ hxy.2.1 with hx | hx <;>
          (simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]; split_ifs <;> omega)
      · simp only [hy₁, hy₂, ↓reduceIte, absDiff_def]
        rcases hstep with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [rw [hx]; rw [hy]] <;> split_ifs <;> omega

private lemma map2Pot7_lip : ∀ p : Coord, ∀ c : MoveCmd, map2Walls p = false →
    match stepCoord p c with
    | some q => map2Walls q = false → map2Pot7 p ≤ map2Pot7 q + 1 | none => True := by
  intro p c hp
  by_cases hwait : c = .wait
  · subst hwait; rw [stepCoord_wait]; exact fun _ ↦ Nat.le_succ _
  · cases hsc : stepCoord p c with
    | none => trivial
    | some q =>
      intro hq
      have hstep := stepCoord_nat_step hwait hsc
      have hw7₁ : p.2.1 = 7 → p.1.1 ≤ 4 ∨ 9 ≤ p.1.1 := map2Walls_false_7 hp
      have hw7₂ : q.2.1 = 7 → q.1.1 ≤ 4 ∨ 9 ≤ q.1.1 := map2Walls_false_7 hq
      have hw10₁ : p.2.1 = 10 → p.1.1 ≤ 7 ∨ 10 ≤ p.1.1 := map2Walls_false_10 hp
      have hw10₂ : q.2.1 = 10 → q.1.1 ≤ 7 ∨ 10 ≤ q.1.1 := map2Walls_false_10 hq
      dsimp only [map2Pot7]; simp only [manhDist_def]
      split_ifs with h1 h2 h3 h4 h5
      · simp only [absDiff_def]
        rcases hstep with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [rw [hx]; rw [hy]] <;> split_ifs <;> omega
      · have hxy : p.2.1 = 6 ∧ q.2.1 = 7 ∧ p.1.1 = q.1.1 := by omega
        rcases hw7₂ hxy.2.1 with hx | hx <;>
          (simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]; split_ifs <;> omega)
      · omega
      · have hxy : p.2.1 = 7 ∧ q.2.1 = 6 ∧ p.1.1 = q.1.1 := by omega
        simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]
      · simp only [absDiff_def]
        rcases hstep with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [rw [hx]; rw [hy]] <;> split_ifs <;> omega
      · have hxy : p.2.1 = 9 ∧ q.2.1 = 10 ∧ p.1.1 = q.1.1 := by omega
        rcases hw10₂ hxy.2.1 with hx | hx <;>
          (simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]; split_ifs <;> omega)
      · omega
      · have hxy : p.2.1 = 10 ∧ q.2.1 = 9 ∧ p.1.1 = q.1.1 := by omega
        rcases hw10₁ hxy.1 with hx | hx <;>
          (simp [hxy.1, hxy.2.1, hxy.2.2, absDiff_def]; split_ifs <;> omega)
      · simp only [absDiff_def]
        rcases hstep with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [rw [hx]; rw [hy]] <;> split_ifs <;> omega

/-- Individual shortest-distance lower bound for every legal Map 2 route. -/
theorem map2_route_arrival_ge {i : Fin 9} {cmds : List MoveCmd}
    (hleg : isLegalRoute map2Walls (map2Starts i) (map2Goals i) cmds = true) :
    map2Dist i ≤ deliveryCost map2Walls (map2Starts i) (map2Goals i) cmds := by
  fin_cases i <;> first
    | exact (by decide : map2Dist 3 = map2Pot3 (map2Starts 3)) ▸
        deliveryCost_ge_of_potential map2Pot3 (by decide) (by decide) map2Pot3_lip hleg
    | exact (by decide : map2Dist 7 = map2Pot7 (map2Starts 7)) ▸
        deliveryCost_ge_of_potential map2Pot7 (by decide) (by decide) map2Pot7_lip hleg
    | exact deliveryCost_ge_manhDist (by decide) (by decide) hleg

/-- Global lower bound `147 ≤ routingLoss map2 x` for ALL legal 9-robot plans on Map 2. -/
theorem map2_loss_ge_147 {x : Fin 9 → List MoveCmd}
    (hleg : ∀ i : Fin 9, isLegalRoute map2Walls (map2Starts i) (map2Goals i) (x i) = true) :
    147 ≤ routingLoss map2Walls map2Starts map2Goals x := by
  simpa [show (∑ i : Fin 9, (map2Dist i : ℝ)) = 147 by norm_num [Fin.sum_univ_succ, map2Dist]]
    using routingLoss_ge_of_dist fun i ↦ map2_route_arrival_ge (hleg i)

/-- Optimality attainment on Map 2 (`F* = 147`): `map2OptRoutes` is legal, conflict-free,
delivers all 9 robots, and attains `routingLoss = 147`. -/
theorem map2_opt_attained :
    (∀ i : Fin 9, isLegalRoute map2Walls (map2Starts i) (map2Goals i) (map2OptRoutes i) = true) ∧
      (∀ i : Fin 9, (firstArrival (map2Goals i)
        (routeTrace (map2Starts i) (map2OptRoutes i))).isSome = true) ∧
      (∀ i j : Fin 9, i < j → pairConflicts (routeTrace (map2Starts i) (map2OptRoutes i))
        (routeTrace (map2Starts j) (map2OptRoutes j)) = 0) ∧
      routingLoss map2Walls map2Starts map2Goals map2OptRoutes = 147 := by
  have h1 : ∀ i : Fin 9,
      isLegalRoute map2Walls (map2Starts i) (map2Goals i) (map2OptRoutes i) = true := by
    decide +kernel
  have h3 := pairsNoConf_of_traces (by decide +kernel :
    pairsNoConf (List.ofFn fun i : Fin 9 ↦ traceListAux 49 (map2Starts i) (map2OptRoutes i)) =
      true)
  have hr : ∀ i : Fin 9,
      evalRouteNat (map2Starts i) (map2OptRoutes i) (map2Dist i) = map2Goals i := by
    decide +kernel
  have ha : ∀ i : Fin 9,
      (firstArrival (map2Goals i) (routeTrace (map2Starts i) (map2OptRoutes i))).isSome = true ∧
      deliveryCost map2Walls (map2Starts i) (map2Goals i) (map2OptRoutes i) = map2Dist i :=
    fun i ↦ arrived_at_le (by fin_cases i <;> decide) (map2_route_arrival_ge (h1 i)) (hr i)
  refine ⟨h1, fun i ↦ (ha i).1, h3, ?_⟩
  rw [routingLoss_eq_of_zero_conf h3]; simp_rw [fun i ↦ (ha i).2]
  norm_num [Fin.sum_univ_succ, map2Dist]

/-- All-waiting initial loss on Map 2 equals `1479` (`appendices/routing-task.tex:41`). -/
theorem map2_allWaiting_loss :
    routingLoss map2Walls map2Starts map2Goals (fun _ ↦ []) = 1479 :=
  routingLoss_allWaiting map2Dist (by decide) (fun i ↦ by fin_cases i <;> decide +kernel)
    (by decide) (by decide)

/-- Both Map 1 and Map 2 have pairwise distinct robot starts and balanced 3-robot blocks. -/
theorem map1_map2_distinct_starts_and_blocks :
    (∀ i j : Fin 9, i ≠ j → map1Starts i ≠ map1Starts j) ∧
      (∀ b : Fin 3, (Finset.univ.filter fun i : Fin 9 ↦ map1Owner i = b).card = 3) ∧
      (∀ i j : Fin 9, i ≠ j → map2Starts i ≠ map2Starts j) ∧
      (∀ b : Fin 3, (Finset.univ.filter fun i : Fin 9 ↦ map2Owner i = b).card = 3) := by
  decide

end MapInstances

/-! ### 2. Safety Threshold, DP Audit Certificates, and Two-Floor Coupling -/

section AuditAndTwoFloors

private lemma sum_eq_add_sum_erase {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (a : α) : ∑ i : α, f i = f a + ∑ i ∈ Finset.univ.erase a, f i :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)).symm

/-- Safety threshold (`sec:main-routing`, `appendices/routing-results.tex:110`): any plan with
`routingLoss < F* + 100` (when `∀ i, dist i ≤ 48` and `∀ i, dist i ≤ deliveryCost i`) delivers
all 9 robots with zero conflicts. -/
theorem safe_of_loss_lt_opt_add_100 (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (dist : Fin 9 → ℕ) (hd_le : ∀ i, dist i ≤ 48) (x : Fin 9 → List MoveCmd)
    (hlb : ∀ i, dist i ≤ deliveryCost walls (starts i) (goals i) (x i))
    (hlt : routingLoss walls starts goals x < (∑ i : Fin 9, (dist i : ℝ)) + 100) :
    (∀ i : Fin 9, (firstArrival (goals i) (routeTrace (starts i) (x i))).isSome = true) ∧
      (∀ i j : Fin 9, i < j → pairConflicts (routeTrace (starts i) (x i))
        (routeTrace (starts j) (x j)) = 0) := by
  let cost : Fin 9 → ℝ := fun i ↦ (deliveryCost walls (starts i) (goals i) (x i) : ℝ)
  let conf : ℝ := ∑ i : Fin 9, ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
    pairConf starts x x i j
  have hloss : routingLoss walls starts goals x = (∑ i : Fin 9, cost i) + 100 * conf :=
    routingLoss_def walls starts goals x
  have hdeliv : (∑ i : Fin 9, (dist i : ℝ)) ≤ ∑ i : Fin 9, cost i :=
    Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hlb i)
  have hconf_nn : 0 ≤ conf :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨fun i₀ ↦ ?_, fun i₀ j₀ hij ↦ ?_⟩
  · by_contra hno
    have hnone : firstArrival (goals i₀) (routeTrace (starts i₀) (x i₀)) = none := by
      cases hfa : firstArrival (goals i₀) (routeTrace (starts i₀) (x i₀)) <;> simp_all
    have h148 := deliveryCost_ge_148_of_not_arrived walls hnone
    have hsd := sum_eq_add_sum_erase (fun i : Fin 9 ↦ (dist i : ℝ)) i₀
    have hsc := sum_eq_add_sum_erase cost i₀
    have hr : ∑ i ∈ Finset.univ.erase i₀, (dist i : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀, cost i :=
      Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hlb i)
    have h100 : (dist i₀ : ℝ) + 100 ≤ cost i₀ := by
      dsimp only [cost]; exact_mod_cast (show dist i₀ + 100 ≤
        deliveryCost walls (starts i₀) (goals i₀) (x i₀) by have := hd_le i₀; omega)
    linarith only [hlt, hloss, hconf_nn, hsd, hsc, hr, h100]
  · by_contra hpos
    have h1 : (1 : ℝ) ≤ pairConf starts x x i₀ j₀ := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hpos)
    have hj := Finset.single_le_sum (f := fun j : Fin 9 ↦ pairConf starts x x i₀ j)
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hij⟩)
    have hi := Finset.single_le_sum
      (f := fun i : Fin 9 ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ i < j),
        pairConf starts x x i j)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
    linarith only [hlt, hloss, hdeliv, h1, hj, hi]

/-- Absolute block objective `A_b^P(u; x)` (`eq:routing-audit-score`). -/
def routingBlockScore (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) : ℝ :=
  routingLocal walls starts goals owner b u +
    100 * ∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ P),
        (pairConflicts (routeTrace (starts i.1) (u i))
          (routeTrace (starts j) (flattenPlan owner x j)) : ℝ)

/-- Definitional expansion of `routingBlockScore`. -/
theorem routingBlockScore_def (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) :
    routingBlockScore walls starts goals owner P b u x =
      routingLocal walls starts goals owner b u +
        100 * ∑ i : {i : Fin 9 // owner i = b},
          ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ P),
            (pairConflicts (routeTrace (starts i.1) (u i))
              (routeTrace (starts j) (flattenPlan owner x j)) : ℝ) := by rfl

/-- Total penalized conflicts (internal + `P`-external) for block plan `u` against `x`. -/
def routingBlockConflicts (starts : Fin 9 → Coord) (owner : Fin 9 → Fin 3)
    (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) : ℕ :=
  (∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1),
      pairConflicts (routeTrace (starts i.1) (u i)) (routeTrace (starts j.1) (u j))) +
    ∑ i : {i : Fin 9 // owner i = b},
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ P),
        pairConflicts (routeTrace (starts i.1) (u i))
          (routeTrace (starts j) (flattenPlan owner x j))

/-- Single-robot relaxed block objective `A_i(u_i; x)` dropping internal owned conflicts
(`appendices/routing-references.tex:117`). -/
def singleRobotScore (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd)
    (i : {i : Fin 9 // owner i = b}) (cmds : List MoveCmd) : ℝ :=
  (deliveryCost walls (starts i.1) (goals i.1) cmds : ℝ) +
    100 * ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ owner j ≠ b ∧ s(i.1, j) ∈ P),
      (pairConflicts (routeTrace (starts i.1) cmds)
        (routeTrace (starts j) (flattenPlan owner x j)) : ℝ)

/-- CBS soft-optimum certificate (`app:routing-references:111-115`). -/
theorem routing_soft_opt_cert (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    [Nonempty {i : Fin 9 // owner i = b}]
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd) (dist : Fin 9 → ℕ)
    (hlb : ∀ (i : {i : Fin 9 // owner i = b}) (cmds : List MoveCmd),
      isLegalRoute walls (starts i.1) (goals i.1) cmds = true →
      dist i.1 ≤ deliveryCost walls (starts i.1) (goals i.1) cmds)
    (u_cbs : {i : Fin 9 // owner i = b} → List MoveCmd)
    (hcbs_opt : ∀ u : {i : Fin 9 // owner i = b} → List MoveCmd,
      (∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true) →
      (∀ i, (firstArrival (goals i.1) (routeTrace (starts i.1) (u i))).isSome = true) →
      routingBlockConflicts starts owner P b u x = 0 →
      routingBlockScore walls starts goals owner P b u_cbs x ≤
        routingBlockScore walls starts goals owner P b u x)
    (dbar : ℝ) (hdbar : dbar = ∑ i : {i : Fin 9 // owner i = b}, (dist i.1 : ℝ))
    (h100 : routingBlockScore walls starts goals owner P b u_cbs x ≤ dbar + 100)
    (h148 : routingBlockScore walls starts goals owner P b u_cbs x ≤
      dbar + Finset.univ.inf' Finset.univ_nonempty fun i : {i : Fin 9 // owner i = b} ↦
        (148 : ℝ) - dist i.1)
    (u : {i : Fin 9 // owner i = b} → List MoveCmd)
    (hu_leg : ∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true) :
    routingBlockScore walls starts goals owner P b u_cbs x ≤
      routingBlockScore walls starts goals owner P b u x := by
  let costFn : {i : Fin 9 // owner i = b} → ℝ :=
    fun i ↦ (deliveryCost walls (starts i.1) (goals i.1) (u i) : ℝ)
  let confR : ℝ := (routingBlockConflicts starts owner P b u x : ℝ)
  have hscore_eq :
      routingBlockScore walls starts goals owner P b u x = (∑ i, costFn i) + 100 * confR := by
    simp only [routingBlockScore, routingLocal_def, routingBlockConflicts, costFn, confR,
      Nat.cast_add, Nat.cast_sum]; ring
  have hdbar_le : dbar ≤ ∑ i, costFn i := by
    rw [hdbar]; exact Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hlb i (u i) (hu_leg i))
  by_cases hdeliv : ∀ i : {i : Fin 9 // owner i = b},
      (firstArrival (goals i.1) (routeTrace (starts i.1) (u i))).isSome = true
  · by_cases hconf : routingBlockConflicts starts owner P b u x = 0
    · exact hcbs_opt u hu_leg hdeliv hconf
    · have hge : (1 : ℝ) ≤ confR := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hconf)
      rw [hscore_eq]; linarith only [h100, hdbar_le, hge]
  · push Not at hdeliv; obtain ⟨i₀, hi₀⟩ := hdeliv
    have hnone : firstArrival (goals i₀.1) (routeTrace (starts i₀.1) (u i₀)) = none := by
      cases hfa : firstArrival (goals i₀.1) (routeTrace (starts i₀.1) (u i₀)) <;> simp_all
    have h148_real : (148 : ℝ) ≤ costFn i₀ :=
      Nat.cast_le.mpr (deliveryCost_ge_148_of_not_arrived walls hnone)
    have hinf_le := Finset.inf'_le (fun i : {i : Fin 9 // owner i = b} ↦ (148 : ℝ) - dist i.1)
      (Finset.mem_univ i₀)
    have hsd : dbar = (dist i₀.1 : ℝ) + ∑ i ∈ Finset.univ.erase i₀, (dist i.1 : ℝ) :=
      hdbar.trans (sum_eq_add_sum_erase (fun i : {i : Fin 9 // owner i = b} ↦ (dist i.1 : ℝ)) i₀)
    have hsc := sum_eq_add_sum_erase costFn i₀
    have hr : ∑ i ∈ Finset.univ.erase i₀, (dist i.1 : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀, costFn i :=
      Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hlb i (u i) (hu_leg i))
    have hconf_nn : (0 : ℝ) ≤ confR := Nat.cast_nonneg _
    rw [hscore_eq]; linarith only [h148, hinf_le, hsd, hsc, hr, h148_real, hconf_nn]

/-- DP relaxation sandwich (`eq:routing-reference-sandwich`):
`∑_{i ∈ I_b} underline A_i ≤ inf_u A_b(u; x) ≤ A_b(w_b; x)`. -/
theorem routing_dp_sandwich (walls : Coord → Bool) (starts goals : Fin 9 → Coord)
    (owner : Fin 9 → Fin 3) (P : Finset (Sym2 (Fin 9))) (b : Fin 3)
    (x : ∀ b' : Fin 3, {i : Fin 9 // owner i = b'} → List MoveCmd)
    (A_min : {i : Fin 9 // owner i = b} → ℝ)
    (hAmin : ∀ i cmds, isLegalRoute walls (starts i.1) (goals i.1) cmds = true →
      A_min i ≤ singleRobotScore walls starts goals owner P b x i cmds)
    (w_b : {u : {i : Fin 9 // owner i = b} → List MoveCmd //
      ∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true}) :
    (∑ i : {i : Fin 9 // owner i = b}, A_min i) ≤
        (⨅ u : {u : {i : Fin 9 // owner i = b} → List MoveCmd //
          ∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true},
          routingBlockScore walls starts goals owner P b u.1 x) ∧
      (⨅ u : {u : {i : Fin 9 // owner i = b} → List MoveCmd //
          ∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true},
          routingBlockScore walls starts goals owner P b u.1 x) ≤
        routingBlockScore walls starts goals owner P b w_b.1 x := by
  let Leg := {u : {i : Fin 9 // owner i = b} → List MoveCmd //
    ∀ i, isLegalRoute walls (starts i.1) (goals i.1) (u i) = true}
  let intConf (u : Leg) : ℝ := 100 * ∑ i : {i : Fin 9 // owner i = b},
    ∑ j ∈ Finset.univ.filter (fun j : {i : Fin 9 // owner i = b} ↦ i.1 < j.1),
      (pairConflicts (routeTrace (starts i.1) (u.1 i)) (routeTrace (starts j.1) (u.1 j)) : ℝ)
  have hscore_ge : ∀ u : Leg,
      ∑ i, A_min i ≤ routingBlockScore walls starts goals owner P b u.1 x := fun u ↦ by
    have hdecomp : routingBlockScore walls starts goals owner P b u.1 x =
        (∑ i, singleRobotScore walls starts goals owner P b x i (u.1 i)) + intConf u := by
      simp only [routingBlockScore, routingLocal_def, singleRobotScore, intConf,
        Finset.sum_add_distrib, Finset.mul_sum]; ring
    have hint_nn : 0 ≤ intConf u := mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hAmin i (u.1 i) (u.2 i)
    linarith
  have : Nonempty Leg := ⟨w_b⟩
  exact ⟨le_ciInf hscore_ge, ciInf_le ⟨∑ i, A_min i, by rintro _ ⟨u, rfl⟩; exact hscore_ge u⟩ w_b⟩

/-- Two-floor combined objective `F₁(x₁) + F₂(x₂)` (`app:routing-two-floors`). -/
def twoFloorLoss (x : (Fin 9 → List MoveCmd) × (Fin 9 → List MoveCmd)) : ℝ :=
  routingLoss map1Walls map1Starts map1Goals x.1 +
    routingLoss map2Walls map2Starts map2Goals x.2

/-- Definitional expansion of `twoFloorLoss`. -/
theorem twoFloorLoss_def (x : (Fin 9 → List MoveCmd) × (Fin 9 → List MoveCmd)) :
    twoFloorLoss x = routingLoss map1Walls map1Starts map1Goals x.1 +
      routingLoss map2Walls map2Starts map2Goals x.2 := by rfl

/-- Two-floor global lower bound `291`, optimal attainment, and all-waiting loss `2955`
(`app:routing-two-floors`). -/
theorem twoFloor_bounds_and_optimum :
    (∀ x, (∀ i, isLegalRoute map1Walls (map1Starts i) (map1Goals i) (x.1 i) = true) →
      (∀ i, isLegalRoute map2Walls (map2Starts i) (map2Goals i) (x.2 i) = true) →
      291 ≤ twoFloorLoss x) ∧
      twoFloorLoss (map1OptRoutes, map2OptRoutes) = 291 ∧
      twoFloorLoss (fun _ ↦ [], fun _ ↦ []) = 2955 := by
  refine ⟨fun x h1 h2 ↦ ?_, ?_, ?_⟩
  · rw [twoFloorLoss_def]; linarith [map1_loss_ge_144 h1, map2_loss_ge_147 h2]
  · rw [twoFloorLoss_def, map1_opt_attained.2.2.2, map2_opt_attained.2.2.2]; norm_num
  · rw [twoFloorLoss_def, map1_allWaiting_loss, map2_allWaiting_loss]; norm_num

/-- Two-floor 6-agent dependency graph (two disjoint triangles) is `3`-colorable (`κ = 3`). -/
theorem depGraph_twoFloor_colorable_3 :
    let N : Fin 2 → Set (Fin 6) := fun f ↦ match f with | 0 => {0, 1, 2} | 1 => {3, 4, 5}
    (depGraph N).Colorable 3 := by
  intro N
  refine ⟨SimpleGraph.Coloring.mk (fun b : Fin 6 ↦ ⟨b.1 % 3, Nat.mod_lt b.1 (by decide)⟩)
    fun {u v} hadj heq ↦ ?_⟩
  rw [depGraph_adj] at hadj; rcases hadj with ⟨hne, f, hf1, hf2⟩
  fin_cases f <;>
    (simp only [N, Set.mem_insert_iff, Set.mem_singleton_iff] at hf1 hf2
     rcases hf1 with rfl | rfl | rfl <;> rcases hf2 with rfl | rfl | rfl <;>
       simp_all [Fin.ext_iff])

end AuditAndTwoFloors

/-! ### 3. Active-Color Divisor, Singleton Realized Colors, and Recorded Trajectory Bounds -/

section DivisorsAndRecordedTrajectory

/-- Active-color divisor `max 1 (min κ |I^k|)` (`min {κ, |I^k|}` when `I^k ≠ ∅`, `1` when
`I^k = ∅`; `appendices/routing-results.tex`, line 276). -/
noncomputable def activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B] (κ : ℕ)
    (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) : ℕ :=
  max 1 (min κ (improvingBlocks F x U).card)

/-- Definitional expansion of `activeColorDivisor`. -/
theorem activeColorDivisor_def {B : Type*} {X : B → Type*} [Fintype B] (κ : ℕ)
    (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) :
    activeColorDivisor κ F x U = max 1 (min κ (improvingBlocks F x U).card) := by rfl

/-- `activeColorDivisor` is always at least `1`. -/
theorem activeColorDivisor_pos {B : Type*} {X : B → Type*} [Fintype B] (κ : ℕ)
    (F : (∀ b, X b) → ℝ) (x U : ∀ b, X b) : 1 ≤ activeColorDivisor κ F x U :=
  le_max_left 1 _

/-- When no block is strictly improving, `activeColorDivisor` defaults to `1`. -/
theorem activeColorDivisor_eq_one_of_eq_empty {B : Type*} {X : B → Type*} [Fintype B] {κ : ℕ}
    {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b} (hemp : improvingBlocks F x U = ∅) :
    activeColorDivisor κ F x U = 1 := by
  simp [activeColorDivisor_def, hemp]

/-- When `0 < κ` and `I^k` is nonempty, `activeColorDivisor κ F x U = min κ |I^k|`. -/
theorem activeColorDivisor_eq_min {B : Type*} {X : B → Type*} [Fintype B] {κ : ℕ}
    (hκ : 0 < κ) {F : (∀ b, X b) → ℝ} {x U : ∀ b, X b} (hne : (improvingBlocks F x U).Nonempty) :
    activeColorDivisor κ F x U = min κ (improvingBlocks F x U).card :=
  max_eq_right (le_min hκ (Finset.card_pos.mpr hne))

/-- Under factor decomposition, any merge `xNext` at least as good as `bestColorMerge` retains at
least a `1 / activeColorDivisor κ F x U` (`= 1 / min {κ, |I^k|}`) fraction of the total verified
gain (`appendices/routing-results.tex`, line 276). -/
theorem merge_gain_ge_div_activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    {κ : ℕ} (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {x xNext U : ∀ b, X b} (hbest : F xNext ≤ F (bestColorMerge F χ x U)) :
    (∑ b : B, verifiedGain F x b (U b)) / (activeColorDivisor κ F x U : ℝ) ≤ F x - F xNext := by
  classical
  have hdiv_pos : (0 : ℝ) < (activeColorDivisor κ F x U : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (activeColorDivisor_pos κ F x U))
  by_cases hne : (improvingBlocks F x U).Nonempty
  · have hκ : 0 < κ := Fin.pos (χ (Classical.arbitrary B))
    let J : Finset (Fin κ) := (improvingBlocks F x U).image χ
    have hJ_card : J.card ≤ activeColorDivisor κ F x U := by
      rw [activeColorDivisor_eq_min hκ hne]
      exact le_min ((Finset.card_le_univ J).trans_eq (Fintype.card_fin κ)) Finset.card_image_le
    have hsum_eq : (∑ b : B, verifiedGain F x b (U b)) = ∑ j ∈ J, colorGainSum F χ x U j := by
      rw [← sum_colorGainSum_eq F χ x U]
      refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_).symm
      rw [colorGainSum_def]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb_not_imp : b ∉ improvingBlocks F x U := fun hbI ↦
        hj (Finset.mem_image.mpr ⟨b, hbI, (Finset.mem_filter.mp hb).2⟩)
      rw [mem_improvingBlocks] at hb_not_imp
      exact le_antisymm (not_lt.mp hb_not_imp) (verifiedGain_nonneg F x b (U b))
    have hdrop : F (bestColorMerge F χ x U) ≤ F x := bestColorMerge_loss_le hF χ x U
    have hdrop_next : 0 ≤ F x - F xNext := by linarith
    rw [div_le_iff₀ hdiv_pos, hsum_eq]
    calc ∑ j ∈ J, colorGainSum F χ x U j
        ≤ ∑ _j ∈ J, (F x - F (bestColorMerge F χ x U)) :=
          Finset.sum_le_sum fun j _ ↦ bestColorMerge_gain_ge_max hF χ x U j
      _ ≤ ∑ _j ∈ J, (F x - F xNext) := Finset.sum_le_sum fun _ _ ↦ by linarith
      _ = (J.card : ℝ) * (F x - F xNext) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (activeColorDivisor κ F x U : ℝ) * (F x - F xNext) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ_card) hdrop_next
      _ = (F x - F xNext) * (activeColorDivisor κ F x U : ℝ) := mul_comm _ _
  · have hemp : improvingBlocks F x U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : (∑ b : B, verifiedGain F x b (U b)) = 0 :=
      (improvingBlocks_eq_empty_iff F x U).mp hemp
    rw [hzero, zero_div]
    linarith [bestColorMerge_loss_le hF χ x U]

/-- `bestColorMerge` itself achieves the sharper `1 / activeColorDivisor κ F x U` gain bound. -/
theorem bestColorMerge_gain_ge_div_activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B}
    {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    (∑ b : B, verifiedGain F x b (U b)) / (activeColorDivisor κ F x U : ℝ) ≤
      F x - F (bestColorMerge F χ x U) :=
  merge_gain_ge_div_activeColorDivisor hF χ le_rfl

/-- Any merge at least as good as `bestColorMerge` has realized colors at most
`activeColorDivisor κ F x U` (`min {κ, |I^k|}` or `1`). -/
theorem realizedColors_le_activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    {κ : ℕ} (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {x xNext U : ∀ b, X b} (hbest : F xNext ≤ F (bestColorMerge F χ x U)) :
    realizedColors F x xNext U ≤ (activeColorDivisor κ F x U : ℝ) := by
  have h1 : (1 : ℝ) ≤ (activeColorDivisor κ F x U : ℝ) :=
    Nat.one_le_cast.mpr (activeColorDivisor_pos κ F x U)
  exact realizedColors_le_of_div_le h1 (merge_gain_ge_div_activeColorDivisor hF χ hbest)

/-- The effective number of colors never exceeds `activeColorDivisor` (`κ_k ≤ min {κ, |I^k|}`). -/
theorem effectiveColors_le_activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ}
    {κ : ℕ} (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ)) (x U : ∀ b, X b) :
    effectiveColors F x U ≤ activeColorDivisor κ F x U := by
  by_cases hne : (improvingBlocks F x U).Nonempty
  · rw [activeColorDivisor_eq_min (Fin.pos (χ (Classical.arbitrary B))) hne]
    exact le_min (effectiveColors_le_colors hF χ x U) (effectiveColors_le_card hne)
  · have hemp : improvingBlocks F x U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [effectiveColors_eq_one_of_eq_empty hemp, activeColorDivisor_eq_one_of_eq_empty hemp]

/-- When all blocks have distinct colors (`Function.Injective χ`, as on complete dependency graphs
such as Map 1 and Map 2), `bestColorMerge` gains exactly `max_b g_b`
(`appendices/routing-results.tex`, line 276). -/
theorem bestColorMerge_gain_eq_max_of_injective {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B}
    {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) (hχ : Function.Injective χ) (x U : ∀ b, X b) :
    F x - F (bestColorMerge F χ x U) =
      Finset.univ.sup' Finset.univ_nonempty (fun b ↦ verifiedGain F x b (U b)) := by
  have hcol_eq : ∀ b : B, colorGainSum F χ x U (χ b) = verifiedGain F x b (U b) := fun b ↦ by
    rw [colorGainSum_def]
    refine (Finset.sum_eq_single b (fun b' hb' hne ↦ ?_) (fun hb ↦ ?_)).trans rfl
    · exact (hne (hχ (Finset.mem_filter.mp hb').2)).elim
    · exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩)).elim
  have hnot_mem : ∀ j : Fin κ, (∀ b : B, χ b ≠ j) → colorGainSum F χ x U j = 0 := fun j hj ↦ by
    rw [colorGainSum_def]
    exact Finset.sum_eq_zero fun b hb ↦ (hj b (Finset.mem_filter.mp hb).2).elim
  obtain ⟨b₀, _, hb₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ verifiedGain F x b (U b))
  refine le_antisymm ?_ ?_
  · rw [bestColorMerge_gain_eq hF]
    by_cases hhit : ∃ b : B, χ b = bestColorIdx F χ x U
    · obtain ⟨b, hb⟩ := hhit
      rw [← hb, hcol_eq b]
      exact Finset.le_sup' (fun b ↦ verifiedGain F x b (U b)) (Finset.mem_univ b)
    · push Not at hhit
      rw [hnot_mem _ hhit, hb₀_max]
      exact verifiedGain_nonneg F x b₀ (U b₀)
  · rw [hb₀_max, ← hcol_eq b₀]
    exact bestColorMerge_gain_ge_max hF χ x U (χ b₀)

/-- Under singleton colors (`Function.Injective χ`), the realized number of colors for
`bestColorMerge` equals `(∑ b, g_b) / (max_b g_b)` whenever at least one block improves
(`appendices/routing-results.tex`, line 276). -/
theorem realizedColors_bestColorMerge_of_injective {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {N : A → Set B}
    {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ} (hF : IsFactorDecomp F N ℓ)
    (χ : (depGraph N).Coloring (Fin κ)) (hχ : Function.Injective χ) {x U : ∀ b, X b}
    (hpos : 0 < ∑ b : B, verifiedGain F x b (U b)) :
    realizedColors F x (bestColorMerge F χ x U) U =
      (∑ b : B, verifiedGain F x b (U b)) /
        Finset.univ.sup' Finset.univ_nonempty (fun b ↦ verifiedGain F x b (U b)) := by
  rw [realizedColors_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'),
    bestColorMerge_gain_eq_max_of_injective hF χ hχ x U]

/-- Sharper recorded single-step bound using `max_b (Q_b D_b - Q_b e*_b - e^U_b)`
(`appendices/routing-results.tex`, line 234). -/
theorem recorded_max_block_rate {B : Type*} {X : B → Type*} [Fintype B] [Nonempty B]
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x xNext U : ∀ b, X b} {eStar eU : B → ℝ}
    (hmax : ∀ b, verifiedGain F x b (U b) ≤ F x - F xNext)
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F xNext ≤ max 0 (gap F x - Finset.univ.sup' Finset.univ_nonempty
      (fun b ↦ realizedQuality L Rhat b x U * bestBlockDecrease F x b -
        realizedQuality L Rhat b x U * eStar b - eU b)) := by
  let Q := realizedQuality L Rhat
  have hblk : ∀ b : B, Q b x U * bestBlockDecrease F x b - Q b x U * eStar b - eU b ≤
      verifiedGain F x b (U b) := fun b ↦ by
    by_cases hDhat : 0 < - surrogateMin L Rhat b x
    · obtain ⟨uStar, huStar_min, huStar_err⟩ := heStar b
      obtain ⟨u₀, hu₀⟩ := exists_minimizer_condChange F x b
      have hcond_le := (huStar_min u₀).trans_eq hu₀
      have hsm_le := surrogateMin_le L Rhat x uStar
      rw [surrogateChange_eq_condChange_add F L Rhat b uStar x] at hsm_le
      have hDhat_lb : bestBlockDecrease F x b - eStar b ≤ - surrogateMin L Rhat b x := by
        linarith [(le_abs_self _).trans huStar_err]
      have hQ_eq : Q b x U * (- surrogateMin L Rhat b x) =
          - surrogateChange L Rhat b (U b) x := by
        rw [show Q = realizedQuality L Rhat from rfl, realizedQuality_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd hDhat h)]
        exact div_mul_cancel₀ _ hDhat.ne'
      have hmul := mul_le_mul_of_nonneg_left hDhat_lb
        (realizedQuality_mem_Icc L Rhat b x U (hscore b)).1
      rw [mul_sub, hQ_eq] at hmul
      linarith [surrogateChange_eq_condChange_add F L Rhat b (U b) x,
        (neg_le_abs _).trans (heU b), neg_condChange_le_verifiedGain F x b (U b)]
    · have hQ_zero : Q b x U = 0 := by
        rw [show Q = realizedQuality L Rhat from rfl, realizedQuality_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hDhat)]
      rw [hQ_zero, zero_mul, zero_mul, sub_zero]
      linarith [(abs_nonneg _).trans (heU b), verifiedGain_nonneg F x b (U b)]
  obtain ⟨b₀, _, _⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ Q b x U * bestBlockDecrease F x b - Q b x U * eStar b - eU b)
  have h1 := hblk b₀; have h2 := hmax b₀; rw [gap_def, gap_def] at *
  exact le_max_of_le_right (by linarith)

/-- Recorded single-step bound (`appendices/routing-results.tex`, line 276) with the active-color
divisor `min {κ, |I^k|}` (`1` when `I^k = ∅`) for any merge beating or matching `bestColorMerge`.
-/
theorem recorded_step_bound_activeColorDivisor {B : Type*} {X : B → Type*} [Fintype B]
    [Nonempty B] [∀ b, Finite (X b)] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ}
    {L : ∀ b, X b → ℝ} {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} {κ : ℕ}
    (hF : IsFactorDecomp F N ℓ) (χ : (depGraph N).Coloring (Fin κ))
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x xNext U : ∀ b, X b} {eStar eU : B → ℝ}
    (hgap : 0 < gap F x) (hbest : F xNext ≤ F (bestColorMerge F χ x U))
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F xNext ≤ min (gap F x)
      ((1 - recordedAlpha F L Rhat x U (activeColorDivisor κ F x U)) * gap F x +
        recordedOffset L Rhat x U eStar eU (activeColorDivisor κ F x U)) := by
  have hd_pos : (0 : ℝ) < (activeColorDivisor κ F x U : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (activeColorDivisor_pos κ F x U))
  have hmono : F xNext ≤ F x := hbest.trans (bestColorMerge_loss_le hF χ x U)
  exact recorded_step_bound hgap hd_pos hmono
    (merge_gain_ge_div_activeColorDivisor hF χ hbest) hscore heStar heU

/-- Recorded single-step bound (`appendices/routing-results.tex`, line 276) with the effective
number of colors `κ_k` (`effectiveColors`) under pairwise factors. -/
theorem recorded_step_bound_effectiveColors {B : Type*} {X : B → Type*} [Fintype B]
    [∀ b, Finite (X b)] {A : Type*} [Fintype A] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {N : A → Set B} {ℓ : A → (∀ b, X b) → ℝ} (hF : IsFactorDecomp F N ℓ)
    (h2 : ∀ a b₁ b₂ b₃, b₁ ∈ N a → b₂ ∈ N a → b₃ ∈ N a → b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃)
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x xNext U : ∀ b, X b} {eStar eU : B → ℝ}
    (hgap : 0 < gap F x) (hbest : F xNext ≤ F (bestCombinationMerge F x U))
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F xNext ≤ min (gap F x)
      ((1 - recordedAlpha F L Rhat x U (effectiveColors F x U)) * gap F x +
        recordedOffset L Rhat x U eStar eU (effectiveColors F x U)) := by
  have heff_pos : (0 : ℝ) < (effectiveColors F x U : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (effectiveColors_pos F x U))
  have hmono : F xNext ≤ F x := hbest.trans (bestCombinationMerge_loss_le F x U)
  have hmerge : (∑ b : B, verifiedGain F x b (U b)) / (effectiveColors F x U : ℝ) ≤
      F x - F xNext :=
    (bestCombinationMerge_gain_ge_effective hF h2 x U).trans (sub_le_sub_left hbest (F x))
  exact recorded_step_bound hgap heff_pos hmono hmerge hscore heStar heU

/-- Recorded single-step bound (`appendices/routing-results.tex`, line 276) with the realized
number of colors `κ^*_k` (`realizedColors`). -/
theorem recorded_step_bound_realizedColors {B : Type*} {X : B → Type*} [Fintype B]
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x xNext U : ∀ b, X b} {eStar eU : B → ℝ}
    (hgap : 0 < gap F x) (hmono : F xNext ≤ F x)
    (hdrop : 0 < (∑ b : B, verifiedGain F x b (U b)) → F xNext < F x)
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) :
    gap F xNext ≤ min (gap F x)
      ((1 - recordedAlpha F L Rhat x U (realizedColors F x xNext U)) * gap F x +
        recordedOffset L Rhat x U eStar eU (realizedColors F x xNext U)) := by
  have hcond : (∑ b : B, verifiedGain F x b (U b)) = 0 ∨ F xNext < F x := by
    by_cases hsum : (∑ b : B, verifiedGain F x b (U b)) = 0
    · exact Or.inl hsum
    · exact Or.inr (hdrop (lt_of_le_of_ne (sum_verifiedGain_nonneg F x U) (Ne.symm hsum)))
  exact recorded_step_bound hgap (realizedColors_pos hcond) hmono
    (sum_verifiedGain_div_realizedColors_le hmono hcond) hscore heStar heU

private lemma floor_verifiedGain_lower_bound {B : Type*} {X : B → Type*}
    [∀ b, Finite (X b)] {F : (∀ b, X b) → ℝ} {L : ∀ b, X b → ℝ}
    {Rhat : ∀ b, X b → (∀ b', X b') → ℝ} {x U : ∀ b, X b} {eStar eU : B → ℝ}
    (hscore : ∀ b, surrogateChange L Rhat b (U b) x ≤ 0)
    (heStar : ∀ b, ∃ uStar : X b,
      (∀ u, condChange F x b uStar ≤ condChange F x b u) ∧
      |Rhat b uStar x - exactCorrection F L b uStar x| ≤ eStar b)
    (heU : ∀ b, |Rhat b (U b) x - exactCorrection F L b (U b) x| ≤ eU b) (b : B) :
    realizedQuality L Rhat b x U * bestBlockDecrease F x b -
      (realizedQuality L Rhat b x U * eStar b + eU b) ≤ verifiedGain F x b (U b) := by
  by_cases hDhat : 0 < - surrogateMin L Rhat b x
  · obtain ⟨uStar, huStar_min, huStar_err⟩ := heStar b
    obtain ⟨u₀, hu₀⟩ := exists_minimizer_condChange F x b
    have hsm_le : surrogateMin L Rhat b x ≤ - bestBlockDecrease F x b + eStar b := by
      have h1 := surrogateMin_le L Rhat x uStar
      rw [surrogateChange_eq_condChange_add F L Rhat b uStar x] at h1
      linarith [huStar_min u₀, hu₀, (le_abs_self _).trans huStar_err]
    have hDhat_lb : bestBlockDecrease F x b - eStar b ≤ - surrogateMin L Rhat b x := by
      linarith [hsm_le]
    have hQ_eq : realizedQuality L Rhat b x U * (- surrogateMin L Rhat b x) =
        - surrogateChange L Rhat b (U b) x := by
      rw [realizedQuality_def]; split_ifs; exact div_mul_cancel₀ _ hDhat.ne'
    have hmul : realizedQuality L Rhat b x U * bestBlockDecrease F x b -
        realizedQuality L Rhat b x U * eStar b ≤ - surrogateChange L Rhat b (U b) x := by
      simpa [mul_sub, hQ_eq] using
        mul_le_mul_of_nonneg_left hDhat_lb (realizedQuality_mem_Icc L Rhat b x U (hscore b)).1
    linarith [surrogateChange_eq_condChange_add F L Rhat b (U b) x,
      (neg_le_abs _).trans (heU b), neg_condChange_le_verifiedGain F x b (U b)]
  · have hQ_zero : realizedQuality L Rhat b x U = 0 := by
      rw [realizedQuality_def]; split_ifs; rfl
    rw [hQ_zero, zero_mul, zero_mul, zero_add, zero_sub]
    linarith [(abs_nonneg _).trans (heU b), verifiedGain_nonneg F x b (U b)]

/-- Two-floor per-floor divisor recorded step bound (`appendices/routing-results.tex`, line 276):
when decoupled floors `1` and `2` separately use positive divisors `κbar₁` and `κbar₂`, the
combined two-floor gap contracts by `min 1 ((∑_f κbar_f⁻¹ ∑_b Q_{f,b} D_{f,b}) / Δ_tot)` plus
the sum of per-floor recorded error offsets. -/
theorem twoFloor_perFloor_divisor_step_bound {B₁ B₂ : Type*} {X₁ : B₁ → Type*}
    {X₂ : B₂ → Type*} [Fintype B₁] [Fintype B₂] [∀ b, Finite (X₁ b)] [∀ b, Finite (X₂ b)]
    {F₁ : (∀ b, X₁ b) → ℝ} {F₂ : (∀ b, X₂ b) → ℝ}
    {L₁ : ∀ b, X₁ b → ℝ} {L₂ : ∀ b, X₂ b → ℝ}
    {Rhat₁ : ∀ b, X₁ b → (∀ b', X₁ b') → ℝ} {Rhat₂ : ∀ b, X₂ b → (∀ b', X₂ b') → ℝ}
    {x₁ xNext₁ U₁ : ∀ b, X₁ b} {x₂ xNext₂ U₂ : ∀ b, X₂ b}
    {eStar₁ eU₁ : B₁ → ℝ} {eStar₂ eU₂ : B₂ → ℝ} {κbar₁ κbar₂ : ℝ}
    (hgap : 0 < gap F₁ x₁ + gap F₂ x₂) (hκ₁ : 0 < κbar₁) (hκ₂ : 0 < κbar₂)
    (hmono₁ : F₁ xNext₁ ≤ F₁ x₁) (hmono₂ : F₂ xNext₂ ≤ F₂ x₂)
    (hmerge₁ : (∑ b : B₁, verifiedGain F₁ x₁ b (U₁ b)) / κbar₁ ≤ F₁ x₁ - F₁ xNext₁)
    (hmerge₂ : (∑ b : B₂, verifiedGain F₂ x₂ b (U₂ b)) / κbar₂ ≤ F₂ x₂ - F₂ xNext₂)
    (hscore₁ : ∀ b, surrogateChange L₁ Rhat₁ b (U₁ b) x₁ ≤ 0)
    (hscore₂ : ∀ b, surrogateChange L₂ Rhat₂ b (U₂ b) x₂ ≤ 0)
    (heStar₁ : ∀ b, ∃ uStar : X₁ b,
      (∀ u, condChange F₁ x₁ b uStar ≤ condChange F₁ x₁ b u) ∧
      |Rhat₁ b uStar x₁ - exactCorrection F₁ L₁ b uStar x₁| ≤ eStar₁ b)
    (heStar₂ : ∀ b, ∃ uStar : X₂ b,
      (∀ u, condChange F₂ x₂ b uStar ≤ condChange F₂ x₂ b u) ∧
      |Rhat₂ b uStar x₂ - exactCorrection F₂ L₂ b uStar x₂| ≤ eStar₂ b)
    (heU₁ : ∀ b, |Rhat₁ b (U₁ b) x₁ - exactCorrection F₁ L₁ b (U₁ b) x₁| ≤ eU₁ b)
    (heU₂ : ∀ b, |Rhat₂ b (U₂ b) x₂ - exactCorrection F₂ L₂ b (U₂ b) x₂| ≤ eU₂ b) :
    let Δ := gap F₁ x₁ + gap F₂ x₂
    let Δ' := gap F₁ xNext₁ + gap F₂ xNext₂
    let prog₁ := ∑ b : B₁, realizedQuality L₁ Rhat₁ b x₁ U₁ * bestBlockDecrease F₁ x₁ b
    let prog₂ := ∑ b : B₂, realizedQuality L₂ Rhat₂ b x₂ U₂ * bestBlockDecrease F₂ x₂ b
    let α := min 1 ((prog₁ / κbar₁ + prog₂ / κbar₂) / Δ)
    let B := recordedOffset L₁ Rhat₁ x₁ U₁ eStar₁ eU₁ κbar₁ +
      recordedOffset L₂ Rhat₂ x₂ U₂ eStar₂ eU₂ κbar₂
    Δ' ≤ min Δ ((1 - α) * Δ + B) := by
  intro Δ Δ' prog₁ prog₂ α B
  have hmono : Δ' ≤ Δ := by dsimp only [Δ, Δ']; rw [gap_def, gap_def, gap_def, gap_def]; linarith
  refine le_min hmono ?_
  have hsum₁ : prog₁ - ∑ b : B₁, (realizedQuality L₁ Rhat₁ b x₁ U₁ * eStar₁ b + eU₁ b) ≤
      ∑ b : B₁, verifiedGain F₁ x₁ b (U₁ b) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun b _ ↦ floor_verifiedGain_lower_bound hscore₁ heStar₁ heU₁ b
  have hsum₂ : prog₂ - ∑ b : B₂, (realizedQuality L₂ Rhat₂ b x₂ U₂ * eStar₂ b + eU₂ b) ≤
      ∑ b : B₂, verifiedGain F₂ x₂ b (U₂ b) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun b _ ↦ floor_verifiedGain_lower_bound hscore₂ heStar₂ heU₂ b
  have hdiv₁ := div_le_div_of_nonneg_right hsum₁ hκ₁.le
  have hdiv₂ := div_le_div_of_nonneg_right hsum₂ hκ₂.le
  rw [sub_div, ← recordedOffset_def] at hdiv₁ hdiv₂
  have hα_le : α * Δ ≤ prog₁ / κbar₁ + prog₂ / κbar₂ := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hgap.le).trans_eq ?_
    exact div_mul_cancel₀ _ hgap.ne'
  have hdrop : (prog₁ / κbar₁ + prog₂ / κbar₂) - B ≤ Δ - Δ' := by
    dsimp only [B, Δ, Δ']; rw [gap_def, gap_def, gap_def, gap_def]; linarith
  linarith

/-- Cross-seed mean upper envelope `Ebar_{k+1} = min { Ebar_k, (1 - αbar_k) Ebar_k + Bbar_k }`
(`appendices/routing-results.tex`, line 258). -/
def meanEnvelope (E₀ : ℝ) (αbar Bbar : ℕ → ℝ) : ℕ → ℝ
  | 0 => E₀
  | k + 1 => let E := meanEnvelope E₀ αbar Bbar k; min E ((1 - αbar k) * E + Bbar k)

/-- Cross-seed mean envelope bound: any nonincreasing trajectory `Δbar` satisfying the
averaged-coefficient recurrence stays below `meanEnvelope E₀ αbar Bbar k`. -/
theorem meanEnvelope_le {E₀ : ℝ} {αbar Bbar Δbar : ℕ → ℝ}
    (h0 : Δbar 0 ≤ E₀) (hα : ∀ k, αbar k ≤ 1)
    (hmono : ∀ k, Δbar (k + 1) ≤ Δbar k)
    (hstep : ∀ k, Δbar (k + 1) ≤ (1 - αbar k) * Δbar k + Bbar k) (k : ℕ) :
    Δbar k ≤ meanEnvelope E₀ αbar Bbar k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [meanEnvelope]
    exact le_min ((hmono k).trans ih) ((hstep k).trans (add_le_add
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα k))) le_rfl))

/-- Held per-seed average trajectory bound (`eq:routing-mean-trajectory-bound`). -/
theorem mean_held_trajectory_le {n : ℕ} (hn : 0 < n) (gapSeq envSeq : Fin n → ℕ → ℝ)
    (Kstop : Fin n → ℕ) (hle : ∀ s k, gapSeq s k ≤ envSeq s k) (k : ℕ) :
    (∑ s : Fin n, gapSeq s (min k (Kstop s))) / (n : ℝ) ≤
      (∑ s : Fin n, envSeq s (min k (Kstop s))) / (n : ℝ) :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ hle s (min k (Kstop s)))
    (Nat.cast_pos.mpr hn).le

/-- Parallel vs. sequential timing bounds (`eq:routing-sequential-control`):
`T_parallel ≤ T_sequential ≤ |B| * T_parallel`. -/
theorem parallel_time_le_sequential {B : Type*} [Fintype B] [Nonempty B] (K : ℕ)
    (t : Fin K → B → ℝ) (ht : ∀ k b, 0 ≤ t k b) :
    (∑ k : Fin K, Finset.univ.sup' Finset.univ_nonempty (t k)) ≤
        (∑ k : Fin K, ∑ b : B, t k b) ∧
      (∑ k : Fin K, ∑ b : B, t k b) ≤
        (Fintype.card B : ℝ) * ∑ k : Fin K, Finset.univ.sup' Finset.univ_nonempty (t k) := by
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, ?_⟩
  · obtain ⟨b₀, _, hb₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (t k)
    rw [hb₀]; exact Finset.single_le_sum (fun b _ ↦ ht k b) (Finset.mem_univ b₀)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (Finset.sum_le_card_nsmul Finset.univ (t k)
      (Finset.univ.sup' Finset.univ_nonempty (t k))
      fun b _ ↦ Finset.le_sup' (t k) (Finset.mem_univ b)).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul])

end DivisorsAndRecordedTrajectory

end Papers.arxiv_2610_28286

end
