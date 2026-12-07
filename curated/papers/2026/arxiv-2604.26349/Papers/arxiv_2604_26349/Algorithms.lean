module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26349.Defs

import Mathlib.Tactic.Linarith

/-!
# Online Baselines and Learning-Augmented Algorithms

Formalizes the concrete online and learning-augmented FIFO buffer management algorithms from
Section 3 and Corollary 1 of `arXiv:2604.26349`:

- **Online baselines (`main.tex:316`, `350`, `380`, `1071`)**: `Greedy` (`greedyAlg`) and
  `Preemptive Greedy` `PG(β)` (`pgAlg`) with `pgBeta = 2 + √3`.
- **Algorithm 1 (`alg:intuitive algorithm`, `main.tex:880-896`)**: `intuitiveAlg`, which follows
  the predicted optimal schedule `OPT(σ̂)` on actual arrivals `σ`.
- **Algorithm 2 and Generalized Framework (`alg:main algorithm`, `main.tex:1055-1097`;
  `cor:generalized framework`, `main.tex:1498-1525`)**: `generalizedFrameworkAlg` (`R(A)`) and
  `mainAlg` (`R(PG(2 + √3))`), together with step-level and invariant lemmas tracking the
  virtual baseline, predicted-optimal value, and switch flag.
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### List Utilities and Baseline Algorithms: `Greedy` and `PG(β)` -/

/-- Erase the first element of a list satisfying a predicate `P`. -/
noncomputable def eraseFirstPred (P : Packet → Prop) : List Packet → List Packet
  | [] => []
  | q :: qs => by
      classical
      exact if P q then qs else q :: eraseFirstPred P qs

@[simp]
theorem eraseFirstPred_nil (P : Packet → Prop) :
    eraseFirstPred P [] = [] := by rfl

/-- Step equation for `eraseFirstPred` on a nonempty list when `P q` holds. -/
theorem eraseFirstPred_cons_pos {P : Packet → Prop} {q : Packet} (hq : P q) (qs : List Packet) :
    eraseFirstPred P (q :: qs) = qs := by
  classical
  simp [eraseFirstPred, hq]

/-- Step equation for `eraseFirstPred` on a nonempty list when `¬ P q`. -/
theorem eraseFirstPred_cons_neg {P : Packet → Prop} {q : Packet} (hq : ¬ P q) (qs : List Packet) :
    eraseFirstPred P (q :: qs) = q :: eraseFirstPred P qs := by
  classical
  simp [eraseFirstPred, hq]

/-- Erasing the first matching element produces a sublist. -/
theorem eraseFirstPred_sublist (P : Packet → Prop) (l : List Packet) :
    List.Sublist (eraseFirstPred P l) l := by
  classical
  induction l with
  | nil => exact List.Sublist.slnil
  | cons q qs ih =>
      simp only [eraseFirstPred]
      split_ifs
      · exact List.sublist_cons_self q qs
      · exact List.Sublist.cons_cons q ih

/-- If some element satisfies `P`, `eraseFirstPred P` reduces length by exactly `1`. -/
theorem eraseFirstPred_length_of_exists {P : Packet → Prop}
    {l : List Packet} (h : ∃ q ∈ l, P q) :
    (eraseFirstPred P l).length + 1 = l.length := by
  classical
  induction l with
  | nil =>
      rcases h with ⟨_, hmem, _⟩
      cases hmem
  | cons q qs ih =>
      simp only [eraseFirstPred]
      split_ifs with hq
      · simp
      · have hex : ∃ r ∈ qs, P r := by
          rcases h with ⟨r, hr, hPr⟩
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact absurd hPr hq
          · exact ⟨r, hmem, hPr⟩
        have hlen := ih hex
        simp only [List.length_cons]
        omega

/-- Split a list around the first element satisfying `P` (when one exists). -/
theorem eraseFirstPred_split {P : Packet → Prop}
    {l : List Packet} (h : ∃ q ∈ l, P q) :
    ∃ (pre suf : List Packet) (q : Packet),
      l = pre ++ q :: suf ∧ eraseFirstPred P l = pre ++ suf ∧ P q ∧
        ∀ r ∈ pre, ¬ P r := by
  classical
  induction l with
  | nil =>
      rcases h with ⟨_, hmem, _⟩
      cases hmem
  | cons a as ih =>
      by_cases ha : P a
      · exact ⟨[], as, a, rfl, by simp [eraseFirstPred, ha], ha, fun _ hmem ↦ by cases hmem⟩
      · have hex : ∃ r ∈ as, P r := by
          rcases h with ⟨r, hr, hPr⟩
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact absurd hPr ha
          · exact ⟨r, hmem, hPr⟩
        rcases ih hex with ⟨pre, suf, q, heq, herase, hPq, hpre⟩
        refine ⟨a :: pre, suf, q, by simp [heq], by simp [eraseFirstPred, ha, herase], hPq, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact ha
        · exact hpre r hmem

/-- Minimum packet value in a nonempty buffer (defaults to `0` on `[]`). -/
def minPacketVal : List Packet → ℝ≥0
  | [] => 0
  | [p] => p.val
  | p :: q :: qs => min p.val (minPacketVal (q :: qs))

@[simp]
theorem minPacketVal_nil : minPacketVal [] = 0 := by rfl

@[simp]
theorem minPacketVal_singleton (p : Packet) : minPacketVal [p] = p.val := by rfl

/-- `minPacketVal l` is a lower bound on the value of every packet in `l`. -/
theorem minPacketVal_le {l : List Packet} {p : Packet} (hp : p ∈ l) :
    minPacketVal l ≤ p.val := by
  induction l with
  | nil => cases hp
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hp
          subst hp
          exact le_rfl
      | cons b bs =>
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hmem)

/-- Every nonempty buffer attains `minPacketVal`. -/
theorem exists_minPacketVal {l : List Packet} (hne : l ≠ []) :
    ∃ q ∈ l, q.val = minPacketVal l := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self, rfl⟩
      | cons b bs =>
          rcases ih (List.cons_ne_nil b bs) with ⟨q, hq, hval⟩
          simp only [minPacketVal]
          by_cases hle : a.val ≤ minPacketVal (b :: bs)
          · exact ⟨a, List.mem_cons_self, by rw [min_eq_left hle]⟩
          · exact ⟨q, List.mem_cons_of_mem a hq, by rw [min_eq_right (le_of_not_ge hle), hval]⟩

/-- Single-packet insertion rule for `Greedy` (Kesselman et al. 2004, `main.tex:380`): if the
buffer has space, append `p`; if full and `minPacketVal buf < p.val`, evict the first minimum-value
packet and append `p`; otherwise drop `p`. -/
noncomputable def greedyInsert (cap : ℕ) (buf : List Packet) (p : Packet) : List Packet := by
  classical
  exact
    if cap = 0 then []
    else if buf.length < cap then buf ++ [p]
    else if minPacketVal buf < p.val then
      eraseFirstPred (fun q ↦ q.val = minPacketVal buf) buf ++ [p]
    else buf

/-- Branch lemma: `greedyInsert` with `cap = 0`. -/
theorem greedyInsert_zero (buf : List Packet) (p : Packet) :
    greedyInsert 0 buf p = [] := by
  classical
  simp [greedyInsert]

/-- Branch lemma: `greedyInsert` when the buffer has free space. -/
theorem greedyInsert_of_lt {cap : ℕ} {buf : List Packet} (h : buf.length < cap) (p : Packet) :
    greedyInsert cap buf p = buf ++ [p] := by
  classical
  have hne : cap ≠ 0 := by omega
  simp [greedyInsert, hne, h]

/-- Branch lemma: `greedyInsert` when the buffer is full and `minPacketVal buf < p.val`. -/
theorem greedyInsert_of_full_lt {cap : ℕ} {buf : List Packet} (hcap : cap ≠ 0)
    (hfull : ¬ buf.length < cap) {p : Packet} (hmin : minPacketVal buf < p.val) :
    greedyInsert cap buf p =
      eraseFirstPred (fun q ↦ q.val = minPacketVal buf) buf ++ [p] := by
  classical
  simp [greedyInsert, hcap, hfull, hmin]

/-- Branch lemma: `greedyInsert` when the buffer is full and `p.val ≤ minPacketVal buf`. -/
theorem greedyInsert_of_full_ge {cap : ℕ} {buf : List Packet} (hcap : cap ≠ 0)
    (hfull : ¬ buf.length < cap) {p : Packet} (hge : p.val ≤ minPacketVal buf) :
    greedyInsert cap buf p = buf := by
  classical
  have hnot : ¬ minPacketVal buf < p.val := not_lt.mpr hge
  simp [greedyInsert, hcap, hfull, hnot]

/-- `greedyInsert` produces a sublist of `buf ++ [p]`. -/
theorem greedyInsert_sublist (cap : ℕ) (buf : List Packet) (p : Packet) :
    List.Sublist (greedyInsert cap buf p) (buf ++ [p]) := by
  classical
  unfold greedyInsert
  split_ifs
  · exact List.nil_sublist _
  · exact List.Sublist.refl _
  · exact List.Sublist.append (eraseFirstPred_sublist _ buf) (List.Sublist.refl _)
  · exact List.sublist_append_left buf [p]

/-- `greedyInsert` preserves the capacity bound `≤ cap`. -/
theorem greedyInsert_length_le (cap : ℕ) {buf : List Packet} (hbuf : buf.length ≤ cap)
    (p : Packet) : (greedyInsert cap buf p).length ≤ cap := by
  classical
  unfold greedyInsert
  split_ifs with h0 hlt hmin
  · simp
  · simp only [List.length_append, List.length_singleton]
    omega
  · have hne : buf ≠ [] := by
      intro hemp
      subst hemp
      simp at hlt
      omega
    have hex := exists_minPacketVal hne
    have hlen := eraseFirstPred_length_of_exists (P := fun q ↦ q.val = minPacketVal buf) hex
    simp only [List.length_append, List.length_singleton]
    omega
  · exact hbuf

/-- The deterministic `Greedy` online algorithm for capacity `cap`. -/
noncomputable def greedyAlg (cap : ℕ) : OnlineAlg cap where
  Mem := Unit
  initMem := ()
  step := fun _ buf arr ↦ ((), arr.foldl (greedyInsert cap) buf)
  sublist_step := by
    intro _ buf arr
    induction arr generalizing buf with
    | nil => simp
    | cons p ps ih =>
        simp only [List.foldl_cons]
        have h1 := ih (greedyInsert cap buf p)
        have h2 := List.Sublist.append (greedyInsert_sublist cap buf p)
          (List.Sublist.refl ps)
        simpa [List.append_assoc] using h1.trans h2
  length_step := by
    intro _ buf arr hbuf
    induction arr generalizing buf with
    | nil => exact hbuf
    | cons p ps ih => exact ih _ (greedyInsert_length_le cap hbuf p)

/-- Post-arrival buffer equation for `greedyAlg`. -/
theorem greedyAlg_step_snd (cap : ℕ) (m : (greedyAlg cap).Mem) (buf arr : List Packet) :
    ((greedyAlg cap).step m buf arr).2 = arr.foldl (greedyInsert cap) buf := by rfl

/-- The Englert–Westermann threshold parameter `β = 2 + √3` (`main.tex:350`, `1071`). -/
noncomputable def pgBeta : ℝ := 2 + Real.sqrt 3

/-- Explicit value of `pgBeta`. -/
theorem pgBeta_eq : pgBeta = 2 + Real.sqrt 3 := by rfl

/-- Lower and upper numerical bounds `3.7 < 2 + √3 < 3.8` (and `1 < pgBeta`). -/
theorem pgBeta_bounds : (37 / 10 : ℝ) < pgBeta ∧ pgBeta < 38 / 10 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith
  have hhi : Real.sqrt 3 < 18 / 10 := by nlinarith
  rw [pgBeta_eq]
  constructor <;> linarith

/-- Single-packet insertion rule for `Preemptive Greedy` `PG(β)` (Kesselman et al. 2005; Englert
and Westermann 2009; `main.tex:316`, `350`, `1071`): upon arrival of `p`, if the buffer contains a
packet `q` with `v(q) ≤ v(p) / β` and `v(q) < v(p)`, proactively preempt the first such packet and
enqueue `p`; otherwise follow `Greedy`. -/
noncomputable def pgInsert (cap : ℕ) (β : ℝ) (buf : List Packet) (p : Packet) : List Packet := by
  classical
  exact
    if cap = 0 then []
    else if ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val then
      eraseFirstPred (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) buf ++ [p]
    else if buf.length < cap then buf ++ [p]
    else if minPacketVal buf < p.val then
      eraseFirstPred (fun q ↦ q.val = minPacketVal buf) buf ++ [p]
    else buf

/-- Branch lemma: `pgInsert` with `cap = 0`. -/
theorem pgInsert_zero (β : ℝ) (buf : List Packet) (p : Packet) :
    pgInsert 0 β buf p = [] := by
  classical
  simp [pgInsert]

/-- Branch lemma: `pgInsert` when a proactive preemption is triggered. -/
theorem pgInsert_of_proactive {cap : ℕ} {β : ℝ} {buf : List Packet} {p : Packet}
    (hcap : cap ≠ 0) (hpro : ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) :
    pgInsert cap β buf p =
      eraseFirstPred (fun q ↦ (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) buf ++ [p] := by
  classical
  simp [pgInsert, hcap, hpro]

/-- Branch lemma: `pgInsert` when no proactive preemption occurs and the buffer has free space. -/
theorem pgInsert_of_no_proactive_lt {cap : ℕ} {β : ℝ} {buf : List Packet} {p : Packet}
    (hno : ¬ ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
    (hlt : buf.length < cap) :
    pgInsert cap β buf p = buf ++ [p] := by
  classical
  have hcap : cap ≠ 0 := by omega
  simp [pgInsert, hcap, hno, hlt]

/-- Branch lemma: `pgInsert` when no proactive preemption occurs and the buffer is full with
`minPacketVal buf < p.val`. -/
theorem pgInsert_of_no_proactive_full_lt {cap : ℕ} {β : ℝ} {buf : List Packet} {p : Packet}
    (hcap : cap ≠ 0)
    (hno : ¬ ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
    (hfull : ¬ buf.length < cap) (hmin : minPacketVal buf < p.val) :
    pgInsert cap β buf p =
      eraseFirstPred (fun q ↦ q.val = minPacketVal buf) buf ++ [p] := by
  classical
  simp [pgInsert, hcap, hno, hfull, hmin]

/-- Branch lemma: `pgInsert` when no proactive preemption occurs and the buffer is full with
`p.val ≤ minPacketVal buf`. -/
theorem pgInsert_of_no_proactive_full_ge {cap : ℕ} {β : ℝ} {buf : List Packet} {p : Packet}
    (hcap : cap ≠ 0)
    (hno : ¬ ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val)
    (hfull : ¬ buf.length < cap) (hge : p.val ≤ minPacketVal buf) :
    pgInsert cap β buf p = buf := by
  classical
  have hnot : ¬ minPacketVal buf < p.val := not_lt.mpr hge
  simp [pgInsert, hcap, hno, hfull, hnot]

/-- When no packet in `buf` triggers proactive preemption for `p`, `pgInsert` agrees identically
with `greedyInsert`. -/
theorem pgInsert_eq_greedyInsert_of_no_proactive {cap : ℕ} {β : ℝ} {buf : List Packet}
    {p : Packet} (hno : ¬ ∃ q ∈ buf, (q.val : ℝ) ≤ (p.val : ℝ) / β ∧ q.val < p.val) :
    pgInsert cap β buf p = greedyInsert cap buf p := by
  classical
  unfold pgInsert greedyInsert
  simp [hno]

/-- `pgInsert` produces a sublist of `buf ++ [p]`. -/
theorem pgInsert_sublist (cap : ℕ) (β : ℝ) (buf : List Packet) (p : Packet) :
    List.Sublist (pgInsert cap β buf p) (buf ++ [p]) := by
  classical
  unfold pgInsert
  split_ifs
  · exact List.nil_sublist _
  · exact List.Sublist.append (eraseFirstPred_sublist _ buf) (List.Sublist.refl _)
  · exact List.Sublist.refl _
  · exact List.Sublist.append (eraseFirstPred_sublist _ buf) (List.Sublist.refl _)
  · exact List.sublist_append_left buf [p]

/-- `pgInsert` preserves the capacity bound `≤ cap`. -/
theorem pgInsert_length_le (cap : ℕ) (β : ℝ) {buf : List Packet} (hbuf : buf.length ≤ cap)
    (p : Packet) : (pgInsert cap β buf p).length ≤ cap := by
  classical
  unfold pgInsert
  split_ifs with h0 hpro hlt hmin
  · simp
  · have hlen := eraseFirstPred_length_of_exists hpro
    simp only [List.length_append, List.length_singleton]
    omega
  · simp only [List.length_append, List.length_singleton]
    omega
  · have hne : buf ≠ [] := by
      intro hemp
      subst hemp
      simp at hlt
      omega
    have hex := exists_minPacketVal hne
    have hlen := eraseFirstPred_length_of_exists (P := fun q ↦ q.val = minPacketVal buf) hex
    simp only [List.length_append, List.length_singleton]
    omega
  · exact hbuf

/-- The deterministic `Preemptive Greedy` algorithm `PG(β)` for capacity `cap`. -/
noncomputable def pgAlg (cap : ℕ) (β : ℝ) : OnlineAlg cap where
  Mem := Unit
  initMem := ()
  step := fun _ buf arr ↦ ((), arr.foldl (pgInsert cap β) buf)
  sublist_step := by
    intro _ buf arr
    induction arr generalizing buf with
    | nil => simp
    | cons p ps ih =>
        simp only [List.foldl_cons]
        have h1 := ih (pgInsert cap β buf p)
        have h2 := List.Sublist.append (pgInsert_sublist cap β buf p)
          (List.Sublist.refl ps)
        simpa [List.append_assoc] using h1.trans h2
  length_step := by
    intro _ buf arr hbuf
    induction arr generalizing buf with
    | nil => exact hbuf
    | cons p ps ih => exact ih _ (pgInsert_length_le cap β hbuf p)

/-- Post-arrival buffer equation for `pgAlg`. -/
theorem pgAlg_step_snd (cap : ℕ) (β : ℝ) (m : (pgAlg cap β).Mem) (buf arr : List Packet) :
    ((pgAlg cap β).step m buf arr).2 = arr.foldl (pgInsert cap β) buf := by rfl

/-! ### Algorithm 1 (`alg:intuitive algorithm`) -/

/-- Keep packets from `avail` in FIFO order matching packets present in `target` (consuming each
matched element from `target` once). -/
noncomputable def matchPackets : List Packet → List Packet → List Packet
  | [], _ => []
  | p :: ps, target => by
      classical
      exact
        if p ∈ target then p :: matchPackets ps (eraseFirstPred (· = p) target)
        else matchPackets ps target

/-- `matchPackets avail target` is a sublist of `avail`. -/
theorem matchPackets_sublist (avail target : List Packet) :
    List.Sublist (matchPackets avail target) avail := by
  classical
  induction avail generalizing target with
  | nil => exact List.Sublist.slnil
  | cons p ps ih =>
      simp only [matchPackets]
      split_ifs
      · exact List.Sublist.cons_cons p (ih _)
      · exact List.Sublist.cons p (ih _)

/-- `matchPackets avail target` has length at most `target.length`. -/
theorem matchPackets_length_le (avail target : List Packet) :
    (matchPackets avail target).length ≤ target.length := by
  classical
  induction avail generalizing target with
  | nil => simp [matchPackets]
  | cons p ps ih =>
      simp only [matchPackets]
      split_ifs with hp
      · have hlen := eraseFirstPred_length_of_exists (P := (· = p)) ⟨p, hp, rfl⟩
        have hrec := ih (eraseFirstPred (· = p) target)
        simp only [List.length_cons]
        omega
      · exact ih target

/-- Process available packets `avail = B ++ arr` by replicating the predicted post-arrival buffer
`optPost`: if `List.Sublist optPost avail`, retain `optPost` identically; otherwise retain the
FIFO-ordered intersection `matchPackets avail optPost`. -/
noncomputable def followOptPost (avail optPost : List Packet) : List Packet := by
  classical
  exact if List.Sublist optPost avail then optPost else matchPackets avail optPost

/-- `followOptPost avail optPost` is always a sublist of `avail`. -/
theorem followOptPost_sublist (avail optPost : List Packet) :
    List.Sublist (followOptPost avail optPost) avail := by
  classical
  unfold followOptPost
  split_ifs with h
  · exact h
  · exact matchPackets_sublist avail optPost

/-- `followOptPost avail optPost` has length at most `optPost.length`. -/
theorem followOptPost_length_le (avail optPost : List Packet) :
    (followOptPost avail optPost).length ≤ optPost.length := by
  classical
  unfold followOptPost
  split_ifs
  · exact le_rfl
  · exact matchPackets_length_le avail optPost

/-- When `optPost` is a sublist of `avail`, `followOptPost` reproduces `optPost` verbatim. -/
theorem followOptPost_eq_of_sublist {avail optPost : List Packet}
    (h : List.Sublist optPost avail) :
    followOptPost avail optPost = optPost := by
  classical
  simp [followOptPost, h]

/-- Execution of Algorithm 1 (`alg:intuitive algorithm`, `main.tex:880-896`) given current buffer
`buf`, remaining actual arrivals `σ`, and remaining predicted optimal post-arrival buffers
`optPosts`. -/
noncomputable def intuitiveRun :
    List Packet → ArrivalSeq → List (List Packet) → List (List Packet)
  | _, [], _ => []
  | buf, arr :: σs, optPosts =>
      let optPost := optPosts.headD []
      let post := followOptPost (buf ++ arr) optPost
      post :: intuitiveRun (transmit post).2 σs optPosts.tail

@[simp]
theorem intuitiveRun_nil (buf : List Packet) (optPosts : List (List Packet)) :
    intuitiveRun buf [] optPosts = [] := by rfl

/-- Step equation for `intuitiveRun`. -/
theorem intuitiveRun_cons (buf arr : List Packet) (σs : ArrivalSeq)
    (optPosts : List (List Packet)) :
    let post := followOptPost (buf ++ arr) (optPosts.headD [])
    intuitiveRun buf (arr :: σs) optPosts = post :: intuitiveRun (transmit post).2 σs optPosts.tail
  := by rfl

/-- `intuitiveRun` always produces a valid schedule when predicted buffers fit in `cap`. -/
theorem intuitiveRun_valid {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {optPosts : List (List Packet)}
    (hlen : ∀ p ∈ optPosts, p.length ≤ cap) :
    ValidSchedule cap B σ (intuitiveRun B σ optPosts) := by
  induction σ generalizing B optPosts with
  | nil => simp [intuitiveRun]
  | cons arr σs ih =>
      rw [intuitiveRun_cons, validSchedule_cons_iff]
      have hhead : (optPosts.headD []).length ≤ cap := by
        cases optPosts with
        | nil => simp
        | cons o os => exact hlen o List.mem_cons_self
      have htail : ∀ p ∈ optPosts.tail, p.length ≤ cap := by
        intro p hp
        cases optPosts with
        | nil => cases hp
        | cons o os => exact hlen p (List.mem_cons_of_mem o hp)
      exact ⟨followOptPost_sublist _ _,
        (followOptPost_length_le _ _).trans hhead,
        ih htail⟩

/-- Algorithm 1 (`alg:intuitive algorithm`, `main.tex:880-896`): blindly follows `OPT(σ̂)` on
actual arrivals `σ`. -/
noncomputable def intuitiveAlg (cap : ℕ) (opt : OptOracle cap) : LearningAugmentedAlg cap where
  run := fun σ σhat ↦ intuitiveRun [] σ (opt.schedule σhat)
  valid := fun _ σhat ↦ intuitiveRun_valid (opt.valid σhat).forall_length_le

/-- Run equation for `intuitiveAlg`. -/
theorem intuitiveAlg_run (cap : ℕ) (opt : OptOracle cap) (σ σhat : ArrivalSeq) :
    (intuitiveAlg cap opt).run σ σhat = intuitiveRun [] σ (opt.schedule σhat) := by rfl

/-! ### Algorithm 2 (`alg:main algorithm`) and Generalized Framework `R(A)` -/

/-- Internal execution state of the generalized switching framework `R(A)`
(`alg:main algorithm`, `main.tex:1055-1097`, and `cor:generalized framework`,
`main.tex:1498-1525`). -/
structure FrameworkState {cap : ℕ} (A : OnlineAlg cap) where
  /-- Whether the protective fallback has permanently switched to `A`. -/
  switched : Bool
  /-- Physical buffer `B^{ALG}` of the algorithm. -/
  algBuf : List Packet
  /-- Auxiliary memory of the physical fallback instance once switched. -/
  algMem : A.Mem
  /-- Cumulative transmitted value `v(ALG_{≤ i})` so far. -/
  algVal : ℝ
  /-- Virtual baseline buffer `B^{A}` continuously simulating `A` on `σ`. -/
  baseBuf : List Packet
  /-- Auxiliary memory of the virtual baseline instance. -/
  baseMem : A.Mem
  /-- Cumulative transmitted value `v(A_{≤ i}(σ))` of the virtual baseline so far. -/
  baseVal : ℝ
  /-- Cumulative transmitted value `v(OPT_{≤ i}(σ̂))` of the predicted optimal schedule so far. -/
  predOptVal : ℝ

/-- Initial state of `R(A)` before step 1. -/
def FrameworkState.init {cap : ℕ} (A : OnlineAlg cap) : FrameworkState A where
  switched := false
  algBuf := []
  algMem := A.initMem
  algVal := 0
  baseBuf := []
  baseMem := A.initMem
  baseVal := 0
  predOptVal := 0

@[simp]
theorem FrameworkState.init_switched {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).switched = false := by rfl

@[simp]
theorem FrameworkState.init_algBuf {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).algBuf = [] := by rfl

@[simp]
theorem FrameworkState.init_algVal {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).algVal = 0 := by rfl

@[simp]
theorem FrameworkState.init_baseBuf {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).baseBuf = [] := by rfl

@[simp]
theorem FrameworkState.init_baseMem {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).baseMem = A.initMem := by rfl

@[simp]
theorem FrameworkState.init_baseVal {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).baseVal = 0 := by rfl

@[simp]
theorem FrameworkState.init_predOptVal {cap : ℕ} (A : OnlineAlg cap) :
    (FrameworkState.init A).predOptVal = 0 := by rfl

/-- One step of the generalized switching framework `R(A)` (`main.tex:1066-1096`).
Threshold inequalities `v(OPT_{≤ i}(σ̂)) / v(ALG_{≤ i}) > ρ` and
`v(A_{≤ i}(σ)) / v(ALG_{≤ i}) > 1` are written in cross-multiplied form
`predOptVal' > ρ * tentVal` and `baseVal' > tentVal` so division by zero is handled faithfully. -/
noncomputable def frameworkStep {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr optPost : List Packet) :
    FrameworkState A × List Packet := by
  classical
  let baseStep := A.step st.baseMem st.baseBuf arr
  let baseTx := transmit baseStep.2
  let baseVal' := st.baseVal + optionVal baseTx.1
  let predOptVal' := st.predOptVal + optionVal (transmit optPost).1
  exact
    if st.switched then
      let algStep := A.step st.algMem st.algBuf arr
      let algTx := transmit algStep.2
      ( { switched := true
          algBuf := algTx.2
          algMem := algStep.1
          algVal := st.algVal + optionVal algTx.1
          baseBuf := baseTx.2
          baseMem := baseStep.1
          baseVal := baseVal'
          predOptVal := predOptVal' },
        algStep.2 )
    else
      let tentPost := followOptPost (st.algBuf ++ arr) optPost
      let tentTx := transmit tentPost
      let tentVal := st.algVal + optionVal tentTx.1
      if predOptVal' > ρ * tentVal ∨ baseVal' > tentVal then
        let algStep := A.step A.initMem [] arr
        let algTx := transmit algStep.2
        ( { switched := true
            algBuf := algTx.2
            algMem := algStep.1
            algVal := st.algVal + optionVal algTx.1
            baseBuf := baseTx.2
            baseMem := baseStep.1
            baseVal := baseVal'
            predOptVal := predOptVal' },
          algStep.2 )
      else
        ( { switched := false
            algBuf := tentTx.2
            algMem := st.algMem
            algVal := tentVal
            baseBuf := baseTx.2
            baseMem := baseStep.1
            baseVal := baseVal'
            predOptVal := predOptVal' },
          tentPost )

/-- Branch equation for `frameworkStep` when already in fallback state (`st.switched = true`). -/
theorem frameworkStep_of_switched {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr optPost : List Packet) (hsw : st.switched = true) :
    let baseStep := A.step st.baseMem st.baseBuf arr
    let baseTx := transmit baseStep.2
    let algStep := A.step st.algMem st.algBuf arr
    let algTx := transmit algStep.2
    frameworkStep A ρ st arr optPost =
      ( { switched := true
          algBuf := algTx.2
          algMem := algStep.1
          algVal := st.algVal + optionVal algTx.1
          baseBuf := baseTx.2
          baseMem := baseStep.1
          baseVal := st.baseVal + optionVal baseTx.1
          predOptVal := st.predOptVal + optionVal (transmit optPost).1 },
        algStep.2 ) := by
  classical
  simp [frameworkStep, hsw]

/-- Branch equation for `frameworkStep` when switching is triggered (`st.switched = false`). -/
theorem frameworkStep_of_trigger {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr optPost : List Packet) (hsw : st.switched = false)
    (htrig :
      st.predOptVal + optionVal (transmit optPost).1 >
        ρ * (st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1) ∨
      st.baseVal + optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1 >
        st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1) :
    let baseStep := A.step st.baseMem st.baseBuf arr
    let baseTx := transmit baseStep.2
    let algStep := A.step A.initMem [] arr
    let algTx := transmit algStep.2
    frameworkStep A ρ st arr optPost =
      ( { switched := true
          algBuf := algTx.2
          algMem := algStep.1
          algVal := st.algVal + optionVal algTx.1
          baseBuf := baseTx.2
          baseMem := baseStep.1
          baseVal := st.baseVal + optionVal baseTx.1
          predOptVal := st.predOptVal + optionVal (transmit optPost).1 },
        algStep.2 ) := by
  classical
  simp [frameworkStep, hsw, htrig]

/-- Branch equation for `frameworkStep` when neither threshold is violated. -/
theorem frameworkStep_of_no_trigger {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr optPost : List Packet) (hsw : st.switched = false)
    (hpred :
      st.predOptVal + optionVal (transmit optPost).1 ≤
        ρ * (st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1))
    (hbase :
      st.baseVal + optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1 ≤
        st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1) :
    let baseStep := A.step st.baseMem st.baseBuf arr
    let baseTx := transmit baseStep.2
    let tentPost := followOptPost (st.algBuf ++ arr) optPost
    let tentTx := transmit tentPost
    frameworkStep A ρ st arr optPost =
      ( { switched := false
          algBuf := tentTx.2
          algMem := st.algMem
          algVal := st.algVal + optionVal tentTx.1
          baseBuf := baseTx.2
          baseMem := baseStep.1
          baseVal := st.baseVal + optionVal baseTx.1
          predOptVal := st.predOptVal + optionVal (transmit optPost).1 },
        tentPost ) := by
  classical
  have hnot : ¬ (st.predOptVal + optionVal (transmit optPost).1 >
      ρ * (st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1) ∨
      st.baseVal + optionVal (transmit (A.step st.baseMem st.baseBuf arr).2).1 >
        st.algVal + optionVal (transmit (followOptPost (st.algBuf ++ arr) optPost)).1) := by
    push Not
    exact ⟨hpred, hbase⟩
  simp [frameworkStep, hsw, hnot]

/-- Multi-step execution of `R(A)` returning the final `FrameworkState` and post-arrival buffer
schedule. -/
noncomputable def frameworkRunAux {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ) :
    FrameworkState A → ArrivalSeq → List (List Packet) →
    FrameworkState A × List (List Packet)
  | st, [], _ => (st, [])
  | st, arr :: σs, optPosts =>
      let res := frameworkStep A ρ st arr (optPosts.headD [])
      let tail := frameworkRunAux A ρ res.1 σs optPosts.tail
      (tail.1, res.2 :: tail.2)

@[simp]
theorem frameworkRunAux_nil {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (optPosts : List (List Packet)) :
    frameworkRunAux A ρ st [] optPosts = (st, []) := by rfl

/-- Step equation for `frameworkRunAux`. -/
theorem frameworkRunAux_cons {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr : List Packet) (σs : ArrivalSeq)
    (optPosts : List (List Packet)) :
    let res := frameworkStep A ρ st arr (optPosts.headD [])
    let tail := frameworkRunAux A ρ res.1 σs optPosts.tail
    frameworkRunAux A ρ st (arr :: σs) optPosts = (tail.1, res.2 :: tail.2) := by rfl

private theorem frameworkStep_valid {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (arr optPost : List Packet)
    (hbuf : st.algBuf.length ≤ cap) (hopt : optPost.length ≤ cap) :
    let res := frameworkStep A ρ st arr optPost
    List.Sublist res.2 (st.algBuf ++ arr) ∧ res.2.length ≤ cap ∧
      res.1.algBuf = (transmit res.2).2 := by
  classical
  unfold frameworkStep
  dsimp only
  split_ifs with hsw htrig
  · exact ⟨A.sublist_step st.algMem st.algBuf arr,
      A.length_step st.algMem st.algBuf arr hbuf, rfl⟩
  · have hsub : List.Sublist (A.step A.initMem [] arr).2 ([] ++ arr) :=
      A.sublist_step A.initMem [] arr
    exact ⟨hsub.trans (by simp),
      A.length_step A.initMem [] arr (Nat.zero_le cap), rfl⟩
  · exact ⟨followOptPost_sublist _ _, (followOptPost_length_le _ _).trans hopt, rfl⟩

/-- `frameworkRunAux` always produces a valid preemptive FIFO schedule. -/
theorem frameworkRunAux_valid {cap : ℕ} (A : OnlineAlg cap) (ρ : ℝ)
    (st : FrameworkState A) (σ : ArrivalSeq) (optPosts : List (List Packet))
    (hbuf : st.algBuf.length ≤ cap) (hopt : ∀ p ∈ optPosts, p.length ≤ cap) :
    ValidSchedule cap st.algBuf σ (frameworkRunAux A ρ st σ optPosts).2 := by
  induction σ generalizing st optPosts with
  | nil => simp [frameworkRunAux]
  | cons arr σs ih =>
      rw [frameworkRunAux_cons, validSchedule_cons_iff]
      have hhead : (optPosts.headD []).length ≤ cap := by
        cases optPosts with
        | nil => simp
        | cons o os => exact hopt o List.mem_cons_self
      have htail : ∀ p ∈ optPosts.tail, p.length ≤ cap := by
        intro p hp
        cases optPosts with
        | nil => cases hp
        | cons o os => exact hopt p (List.mem_cons_of_mem o hp)
      have hstep := frameworkStep_valid A ρ st arr (optPosts.headD []) hbuf hhead
      refine ⟨hstep.1, hstep.2.1, ?_⟩
      rw [← hstep.2.2]
      exact ih _ optPosts.tail
        (by rw [hstep.2.2]; exact (transmit_snd_length_le _).trans hstep.2.1) htail

/-- The generalized learning-augmented framework `R(A)` (`cor:generalized framework`,
`main.tex:1498-1525`) parameterized by fallback algorithm `A` and threshold `ρ`. -/
noncomputable def generalizedFrameworkAlg (cap : ℕ) (opt : OptOracle cap)
    (A : OnlineAlg cap) (ρ : ℝ) : LearningAugmentedAlg cap where
  run := fun σ σhat ↦ (frameworkRunAux A ρ (FrameworkState.init A) σ (opt.schedule σhat)).2
  valid := fun σ σhat ↦
    frameworkRunAux_valid A ρ (FrameworkState.init A) σ (opt.schedule σhat)
      (Nat.zero_le cap) (opt.valid σhat).forall_length_le

/-- Run equation for `generalizedFrameworkAlg`. -/
theorem generalizedFrameworkAlg_run (cap : ℕ) (opt : OptOracle cap)
    (A : OnlineAlg cap) (ρ : ℝ) (σ σhat : ArrivalSeq) :
    (generalizedFrameworkAlg cap opt A ρ).run σ σhat =
      (frameworkRunAux A ρ (FrameworkState.init A) σ (opt.schedule σhat)).2 := by rfl

/-- Algorithm 2 (`alg:main algorithm`, `main.tex:1055-1097`): the main learning-augmented
algorithm obtained by instantiating `R(A)` with `A = PG(2 + √3)`. -/
noncomputable def mainAlg (cap : ℕ) (opt : OptOracle cap) (ρ : ℝ) : LearningAugmentedAlg cap :=
  generalizedFrameworkAlg cap opt (pgAlg cap pgBeta) ρ

/-- `mainAlg` is `generalizedFrameworkAlg` instantiated with `PG(2 + √3)`. -/
theorem mainAlg_eq_generalized (cap : ℕ) (opt : OptOracle cap) (ρ : ℝ) :
    mainAlg cap opt ρ = generalizedFrameworkAlg cap opt (pgAlg cap pgBeta) ρ := by rfl

end Papers.arxiv_2604_26349

end
