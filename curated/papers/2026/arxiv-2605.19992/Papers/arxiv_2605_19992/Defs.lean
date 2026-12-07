module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu, Jiye
   Zhang, "Robust synchronization for multi-agent systems governed by PDEs with observable and
   unobservable disturbances", arXiv:2605.19992 (v1), https://arxiv.org/abs/2605.19992. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Order.Compact

/-!
# Problem Domains, Max-Norms, Cyclic Agent Topology, and Gain Constants

This module formalizes the foundational notation, space-time domains, continuous maximum norms,
cyclic graph indexing, and system/gain constants from Sections 1, 2, and 3.2 of Yongchun Bi, Jun
Zheng, Guchuan Zhu, and Jiye Zhang, *Robust synchronization for multi-agent systems governed by PDEs
with observable and unobservable disturbances* (`arXiv:2605.19992v1`):

1. **Domains and continuous max-norms**: space-time domains $Q_\tau = (0, 1) \times (0, \tau)$,
   $\overline{Q}_\tau = [0, 1] \times [0, \tau]$, $Q_\infty = (0, 1) \times (0, \infty)$, and
   $\overline{Q}_\infty = [0, 1] \times [0, \infty)$, together with the uniform max-norms
   $\|h\|_{C([0,1])}$ (`normC01`), $\|d\|_{C([0,t])}$ (`normC0T`), and
   $\|f\|_{C(\overline{Q}_t)}$ (`normCQt`).
2. **Cyclic agent topology and gain constants**: cyclic predecessor indexing `prevAgent`,
   successor indexing `nextAgent`, multi-step shift `shiftAgent` on `Fin N`, system parameters
   `MASParams N` ($\alpha > 0$, $\lambda > 0$, $l > 0$, $k_i \in (0, l)$), and the cyclic gain
   constants $\mathcal{N}$, $\mathcal{M}_i^{\mathrm{cyc}}$, $\mathcal{M}_i$, $\mathcal{C}_i$,
   $\widetilde{\mathcal{C}}_i$, $\mathcal{K}_{j,m}$, $\mathcal{H}_{i,j}^{\mathrm{cyc}}$,
   $\mathcal{H}_{i,j}$, and $\widetilde{\mathcal{H}}_{i,j}$, as well as the max-over-agents
   operators `maxAgent` and `maxAgentPair`.

## Main declarations

* `Papers.arxiv_2605_19992.qTau`, `Papers.arxiv_2605_19992.qBarTau`,
  `Papers.arxiv_2605_19992.qInfty`, `Papers.arxiv_2605_19992.qBarInfty`
* `Papers.arxiv_2605_19992.normC01`, `Papers.arxiv_2605_19992.normC0T`,
  `Papers.arxiv_2605_19992.normCQt`
* `Papers.arxiv_2605_19992.prevAgent`, `Papers.arxiv_2605_19992.nextAgent`,
  `Papers.arxiv_2605_19992.shiftAgent`
* `Papers.arxiv_2605_19992.MASParams`, `Papers.arxiv_2605_19992.MASParams.calN`,
  `Papers.arxiv_2605_19992.MASParams.calMCyclic`, `Papers.arxiv_2605_19992.MASParams.calM`,
  `Papers.arxiv_2605_19992.MASParams.calC`, `Papers.arxiv_2605_19992.MASParams.tildeCalC`,
  `Papers.arxiv_2605_19992.MASParams.calK`, `Papers.arxiv_2605_19992.MASParams.calHCyclic`,
  `Papers.arxiv_2605_19992.MASParams.calH`, `Papers.arxiv_2605_19992.MASParams.tildeCalH`
* `Papers.arxiv_2605_19992.maxAgent`, `Papers.arxiv_2605_19992.maxAgentPair`

## Source correspondence

* `MAS_arxive_0515.tex`, Section 1 (Notation, lines 217–234),
  Section 2 (lines 236–265), and Section 3 (lines 509–584).

## Formalization Notes

None in this module (see `Papers.arxiv_2605_19992.ExamplesAndErrata` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2605_19992

/-! ### Section 1: Space-time domains and continuous max-norms -/

/-- The open spatial-temporal cylinder $Q_\tau := (0, 1) \times (0, \tau)$ for $\tau > 0$. -/
@[expose] def qTau (τ : ℝ) : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 τ

/-- The closed spatial-temporal cylinder $\overline{Q}_\tau := [0, 1] \times [0, \tau]$. -/
@[expose] def qBarTau (τ : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 τ

/-- The open semi-infinite spatial-temporal cylinder $Q_\infty := (0, 1) \times (0, \infty)$. -/
@[expose] def qInfty : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0

/-- The closed semi-infinite spatial-temporal cylinder
$\overline{Q}_\infty := [0, 1] \times [0, \infty)$. -/
@[expose] def qBarInfty : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ici 0

theorem qTau_def (τ : ℝ) : qTau τ = Ioo 0 1 ×ˢ Ioo 0 τ := by unfold qTau; rfl
theorem qBarTau_def (τ : ℝ) : qBarTau τ = Icc 0 1 ×ˢ Icc 0 τ := by unfold qBarTau; rfl
theorem qInfty_def : qInfty = Ioo 0 1 ×ˢ Ioi 0 := by unfold qInfty; rfl
theorem qBarInfty_def : qBarInfty = Icc 0 1 ×ˢ Ici 0 := by unfold qBarInfty; rfl

/-- The maximum norm $\|h\|_{C([0,1])} := \sup_{x \in [0, 1]} |h(x)|$ on $[0, 1]$. -/
def normC01 (h : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |h x|) '' Icc (0 : ℝ) 1)

/-- The maximum norm $\|d\|_{C([0,T])} := \sup_{s \in [0, T]} |d(s)|$ on $[0, T]$. -/
def normC0T (T : ℝ) (d : ℝ → ℝ) : ℝ := sSup ((fun s ↦ |d s|) '' Icc (0 : ℝ) T)

/-- The maximum norm $\|f\|_{C(\overline{Q}_T)} := \sup_{(x, s) \in [0,1] \times [0,T]} |f(x, s)|$
on $\overline{Q}_T = [0, 1] \times [0, T]$. -/
def normCQt (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' qBarTau T)

theorem normC01_def (h : ℝ → ℝ) : normC01 h = sSup ((fun x ↦ |h x|) '' Icc (0 : ℝ) 1) := by
  unfold normC01; rfl
theorem normC0T_def (T : ℝ) (d : ℝ → ℝ) :
    normC0T T d = sSup ((fun s ↦ |d s|) '' Icc (0 : ℝ) T) := by unfold normC0T; rfl
theorem normCQt_def (T : ℝ) (f : ℝ → ℝ → ℝ) :
    normCQt T f = sSup ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' qBarTau T) := by unfold normCQt; rfl

@[simp] theorem normC01_nonneg (h : ℝ → ℝ) : 0 ≤ normC01 h := by
  apply Real.sSup_nonneg; rintro _ ⟨x, _, rfl⟩; exact abs_nonneg (h x)

@[simp] theorem normC0T_nonneg (T : ℝ) (d : ℝ → ℝ) : 0 ≤ normC0T T d := by
  apply Real.sSup_nonneg; rintro _ ⟨s, _, rfl⟩; exact abs_nonneg (d s)

@[simp] theorem normCQt_nonneg (T : ℝ) (f : ℝ → ℝ → ℝ) : 0 ≤ normCQt T f := by
  apply Real.sSup_nonneg; rintro _ ⟨p, _, rfl⟩; exact abs_nonneg (f p.1 p.2)

private lemma bddAbove_abs_image_Icc {a b : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) :
    BddAbove ((fun x ↦ |h x|) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hh.abs).bddAbove

private lemma bddAbove_abs_image_qBarTau {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (qBarTau T)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |f p.1 p.2|) '' qBarTau T) :=
  ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hf.abs).bddAbove

/-- Pointwise evaluation bound $|h(x)| \le \|h\|_{C([0,1])}$ for $h \in C([0,1])$ and
$x \in [0, 1]$. -/
theorem abs_le_normC01 {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : |h x| ≤ normC01 h :=
  le_csSup (bddAbove_abs_image_Icc hh) ⟨x, hx, rfl⟩

/-- Upper bound criterion for $\|h\|_{C([0,1])}$. -/
theorem normC01_le {h : ℝ → ℝ} {M : ℝ}
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ M) : normC01 h ≤ M := by
  apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨x, hx, rfl⟩; exact hbound x hx

/-- Equivalence characterization $\|h\|_{C([0,1])} \le M \leftrightarrow \forall x \in [0,1],
|h(x)| \le M$ for continuous $h$. -/
theorem normC01_le_iff {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) {M : ℝ} :
    normC01 h ≤ M ↔ ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ M :=
  ⟨fun hle _ hx ↦ (abs_le_normC01 hh hx).trans hle, normC01_le⟩

@[simp] theorem normC01_zero : normC01 (fun _ ↦ 0) = 0 :=
  le_antisymm (normC01_le fun _ _ ↦ by simp) (normC01_nonneg _)

@[simp] theorem normC01_neg (h : ℝ → ℝ) : normC01 (fun x ↦ -h x) = normC01 h := by
  simp only [normC01, abs_neg]

theorem normC01_sub_comm (h₁ h₂ : ℝ → ℝ) :
    normC01 (fun x ↦ h₁ x - h₂ x) = normC01 (fun x ↦ h₂ x - h₁ x) := by
  simp only [normC01, abs_sub_comm]

/-- Triangle inequality for $\|\cdot\|_{C([0,1])}$. -/
theorem normC01_add_le {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 1)) (hh₂ : ContinuousOn h₂ (Icc 0 1)) :
    normC01 (fun x ↦ h₁ x + h₂ x) ≤ normC01 h₁ + normC01 h₂ :=
  normC01_le fun x hx ↦ (abs_add_le (h₁ x) (h₂ x)).trans
    (add_le_add (abs_le_normC01 hh₁ hx) (abs_le_normC01 hh₂ hx))

/-- Triangle inequality for differences in $\|\cdot\|_{C([0,1])}$. -/
theorem normC01_sub_le {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousOn h₁ (Icc 0 1)) (hh₂ : ContinuousOn h₂ (Icc 0 1)) :
    normC01 (fun x ↦ h₁ x - h₂ x) ≤ normC01 h₁ + normC01 h₂ :=
  normC01_le fun x hx ↦ by
    calc |h₁ x - h₂ x| = |h₁ x + -h₂ x| := by rw [sub_eq_add_neg]
      _ ≤ |h₁ x| + |h₂ x| := by simpa only [abs_neg] using abs_add_le (h₁ x) (-h₂ x)
      _ ≤ normC01 h₁ + normC01 h₂ :=
        add_le_add (abs_le_normC01 hh₁ hx) (abs_le_normC01 hh₂ hx)

/-- Homogeneous scaling of $\|\cdot\|_{C([0,1])}$ by a nonnegative factor $c \ge 0$. -/
theorem normC01_const_mul {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) {c : ℝ} (hc : 0 ≤ c) :
    normC01 (fun x ↦ c * h x) = c * normC01 h := by
  apply le_antisymm
  · apply normC01_le; intro x hx
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_le_normC01 hh hx) hc
  · rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp
    · rw [← le_div_iff₀' hcpos]
      have hch : ContinuousOn (fun x ↦ c * h x) (Icc 0 1) := continuousOn_const.mul hh
      apply normC01_le; intro x hx
      have h1 : c * |h x| = |c * h x| := by rw [abs_mul, abs_of_pos hcpos]
      rw [le_div_iff₀' hcpos, h1]
      exact abs_le_normC01 hch hx

/-- Pointwise evaluation bound $|d(s)| \le \|d\|_{C([0,T])}$ for $d \in C([0,T])$ and
$s \in [0, T]$. -/
theorem abs_le_normC0T {T : ℝ} {d : ℝ → ℝ} (hd : ContinuousOn d (Icc 0 T)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) : |d s| ≤ normC0T T d :=
  le_csSup (bddAbove_abs_image_Icc hd) ⟨s, hs, rfl⟩

/-- Upper bound criterion for $\|d\|_{C([0,T])}$ when $T \ge 0$. -/
theorem normC0T_le {T : ℝ} (hT : 0 ≤ T) {d : ℝ → ℝ} {M : ℝ}
    (hbound : ∀ s ∈ Icc (0 : ℝ) T, |d s| ≤ M) : normC0T T d ≤ M := by
  apply csSup_le ((Set.nonempty_Icc.mpr hT).image _)
  rintro _ ⟨s, hs, rfl⟩; exact hbound s hs

@[simp] theorem normC0T_zero {T : ℝ} (hT : 0 ≤ T) : normC0T T (fun _ ↦ 0) = 0 :=
  le_antisymm (normC0T_le hT fun _ _ ↦ by simp) (normC0T_nonneg T _)

@[simp] theorem normC0T_neg (T : ℝ) (d : ℝ → ℝ) : normC0T T (fun s ↦ -d s) = normC0T T d := by
  simp only [normC0T, abs_neg]

/-- Triangle inequality for $\|\cdot\|_{C([0,T])}$. -/
theorem normC0T_add_le {T : ℝ} (hT : 0 ≤ T) {d₁ d₂ : ℝ → ℝ}
    (hd₁ : ContinuousOn d₁ (Icc 0 T)) (hd₂ : ContinuousOn d₂ (Icc 0 T)) :
    normC0T T (fun s ↦ d₁ s + d₂ s) ≤ normC0T T d₁ + normC0T T d₂ :=
  normC0T_le hT fun s hs ↦ (abs_add_le (d₁ s) (d₂ s)).trans
    (add_le_add (abs_le_normC0T hd₁ hs) (abs_le_normC0T hd₂ hs))

/-- Monotonicity of $\|d\|_{C([0,t])}$ with respect to the time horizon $0 \le t \le T$. -/
theorem normC0T_mono {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 T)) : normC0T t d ≤ normC0T T d :=
  normC0T_le ht fun _ hs ↦ abs_le_normC0T hd ⟨hs.1, hs.2.trans htT⟩

/-- Exponential weight removal
$e^{-\sigma T} \|e^{\sigma \cdot} d\|_{C([0,T])} \le \|d\|_{C([0,T])}$ for $\sigma \ge 0$ and
$T \ge 0$. -/
theorem exp_neg_mul_normC0T_exp_mul_le {T σ : ℝ} (hT : 0 ≤ T) (hσ : 0 ≤ σ) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc 0 T)) :
    Real.exp (-σ * T) * normC0T T (fun s ↦ Real.exp (σ * s) * d s) ≤ normC0T T d := by
  rw [← le_div_iff₀' (Real.exp_pos (-σ * T))]
  apply normC0T_le hT; intro s hs
  rw [abs_mul, abs_of_pos (Real.exp_pos _), le_div_iff₀' (Real.exp_pos _),
    ← mul_assoc, ← Real.exp_add]
  have hexp : Real.exp (-σ * T + σ * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2])
  exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans
    ((one_mul _).le.trans (abs_le_normC0T hd hs))

/-- Pointwise evaluation bound $|f(x, s)| \le \|f\|_{C(\overline{Q}_T)}$ for
$(x, s) \in [0, 1] \times [0, T]$. -/
theorem abs_le_normCQt {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (qBarTau T)) {x s : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) T) : |f x s| ≤ normCQt T f :=
  le_csSup (bddAbove_abs_image_qBarTau hf) ⟨(x, s), ⟨hx, hs⟩, rfl⟩

/-- Upper bound criterion for $\|f\|_{C(\overline{Q}_T)}$ when $T \ge 0$. -/
theorem normCQt_le {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ} {M : ℝ}
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T, |f x s| ≤ M) :
    normCQt T f ≤ M := by
  have hne : (qBarTau T).Nonempty :=
    (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hT)
  apply csSup_le (hne.image _); rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩; exact hbound x hx s hs

@[simp] theorem normCQt_zero {T : ℝ} (hT : 0 ≤ T) : normCQt T (fun _ _ ↦ 0) = 0 :=
  le_antisymm (normCQt_le hT fun _ _ _ _ ↦ by simp) (normCQt_nonneg T _)

@[simp] theorem normCQt_neg (T : ℝ) (f : ℝ → ℝ → ℝ) :
    normCQt T (fun x s ↦ -f x s) = normCQt T f := by
  simp only [normCQt, abs_neg]

/-- Monotonicity of $\|f\|_{C(\overline{Q}_t)}$ with respect to the time horizon $0 \le t \le T$
(Equation (48) in the source paper). -/
theorem normCQt_mono {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (qBarTau T)) :
    normCQt t f ≤ normCQt T f :=
  normCQt_le ht fun _ hx _ hs ↦ abs_le_normCQt hf hx ⟨hs.1, hs.2.trans htT⟩

/-- Exponential weight removal
$e^{-\sigma T} \|e^{\sigma \cdot} f\|_{C(\overline{Q}_T)} \le \|f\|_{C(\overline{Q}_T)}$ for
$\sigma \ge 0$ and $T \ge 0$. -/
theorem exp_neg_mul_normCQt_exp_mul_le {T σ : ℝ} (hT : 0 ≤ T) (hσ : 0 ≤ σ) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (qBarTau T)) :
    Real.exp (-σ * T) * normCQt T (fun x s ↦ Real.exp (σ * s) * f x s) ≤ normCQt T f := by
  rw [← le_div_iff₀' (Real.exp_pos (-σ * T))]
  apply normCQt_le hT; intro x hx s hs
  rw [abs_mul, abs_of_pos (Real.exp_pos _), le_div_iff₀' (Real.exp_pos _),
    ← mul_assoc, ← Real.exp_add]
  have hexp : Real.exp (-σ * T + σ * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hs.2])
  exact (mul_le_mul_of_nonneg_right hexp (abs_nonneg _)).trans
    ((one_mul _).le.trans (abs_le_normCQt hf hx hs))

/-! ### Section 2: Cyclic agent indexing and multi-agent gain constants -/

/-- Cyclic predecessor agent in the directed cycle graph on $N$ agents: agent $0$ (1-indexed agent
$1$) receives information from agent $N - 1$ (1-indexed agent $N$), and agent $i > 0$ receives
information from agent $i - 1$. -/
def prevAgent {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Cyclic successor agent in the directed cycle graph on $N$ agents. -/
def nextAgent {N : ℕ} [NeZero N] (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Multi-step cyclic predecessor shift: `shiftAgent i m` steps $m$ times backward along the
directed cycle. -/
def shiftAgent {N : ℕ} [NeZero N] (i : Fin N) (m : ℕ) : Fin N :=
  ⟨(i.val + N * (m + 1) - m) % N, Nat.mod_lt _ (NeZero.pos N)⟩

theorem prevAgent_def {N : ℕ} [NeZero N] (i : Fin N) :
    prevAgent i = ⟨(i.val + N - 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by unfold prevAgent; rfl

theorem nextAgent_def {N : ℕ} [NeZero N] (i : Fin N) :
    nextAgent i = ⟨(i.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by unfold nextAgent; rfl

theorem shiftAgent_def {N : ℕ} [NeZero N] (i : Fin N) (m : ℕ) :
    shiftAgent i m = ⟨(i.val + N * (m + 1) - m) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  unfold shiftAgent; rfl

@[simp] theorem shiftAgent_zero {N : ℕ} [NeZero N] (i : Fin N) : shiftAgent i 0 = i := by
  ext; simp [shiftAgent, Nat.mod_eq_of_lt i.isLt]

@[simp] theorem shiftAgent_one {N : ℕ} [NeZero N] (i : Fin N) :
    shiftAgent i 1 = prevAgent i := by
  ext; dsimp [shiftAgent, prevAgent]
  have hpos : 0 < N := NeZero.pos N
  have h1 : i.val + N * 2 - 1 = (i.val + N - 1) + N := by omega
  rw [h1, Nat.add_mod_right]

@[simp] theorem shiftAgent_self {N : ℕ} [NeZero N] (i : Fin N) : shiftAgent i N = i := by
  ext; dsimp [shiftAgent]
  have h1 : i.val + N * (N + 1) - N = i.val + N * N := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.add_sub_cancel]
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

theorem shiftAgent_succ {N : ℕ} [NeZero N] (i : Fin N) (m : ℕ) :
    shiftAgent i (m + 1) = prevAgent (shiftAgent i m) := by
  ext; dsimp [shiftAgent, prevAgent]
  have hpos : 0 < N := NeZero.pos N
  have hle : m < N * (m + 1) :=
    (Nat.lt_succ_self m).trans_le ((Nat.one_mul (m + 1)).symm.le.trans
      (Nat.mul_le_mul_right (m + 1) hpos))
  have h1 : ((i.val + N * (m + 1) - m) % N + N - 1) % N =
      ((i.val + N * (m + 1) - m) % N + (N - 1)) % N := by congr 1; omega
  have h2 : i.val + N * (m + 1) - m + (N - 1) = i.val + N * (m + 2) - (m + 1) := by
    have : N * (m + 2) = N * (m + 1) + N := by ring
    omega
  rw [h1, Nat.mod_add_mod, h2]

theorem shiftAgent_add {N : ℕ} [NeZero N] (i : Fin N) (a b : ℕ) :
    shiftAgent i (a + b) = shiftAgent (shiftAgent i a) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, shiftAgent_succ, ih, ← shiftAgent_succ]

theorem shiftAgent_prevAgent {N : ℕ} [NeZero N] (i : Fin N) (m : ℕ) :
    shiftAgent (prevAgent i) m = shiftAgent i (m + 1) := by
  rw [← shiftAgent_one, ← shiftAgent_add, Nat.add_comm]

theorem prevAgent_nextAgent {N : ℕ} [NeZero N] (i : Fin N) :
    prevAgent (nextAgent i) = i := by
  ext; have hpos : 0 < N := NeZero.pos N; dsimp [prevAgent, nextAgent]
  calc ((i.val + 1) % N + N - 1) % N
      = ((i.val + 1) % N + (N - 1)) % N := by congr 1; omega
    _ = (i.val + 1 + (N - 1)) % N := by rw [Nat.mod_add_mod]
    _ = (i.val + N) % N := by congr 1; omega
    _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem nextAgent_prevAgent {N : ℕ} [NeZero N] (i : Fin N) :
    nextAgent (prevAgent i) = i := by
  ext; have hpos : 0 < N := NeZero.pos N; dsimp [prevAgent, nextAgent]
  calc ((i.val + N - 1) % N + 1) % N
      = (i.val + N - 1 + 1) % N := by rw [Nat.mod_add_mod]
    _ = (i.val + N) % N := by congr 1; omega
    _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem prevAgent_bijective {N : ℕ} [NeZero N] :
    Function.Bijective (prevAgent (N := N)) :=
  ⟨Function.LeftInverse.injective nextAgent_prevAgent,
    Function.RightInverse.surjective prevAgent_nextAgent⟩

/-- Physical and control parameters of the $N$-agent parabolic PDE system (Equations (1), (5),
and (6)): diffusion coefficient $\alpha > 0$, reaction/damping rate $\lambda > 0$, Robin boundary
parameter $l > 0$, and distributed control gains $k_i \in (0, l)$ for $i \in \{1, \dots, N\}$. -/
@[ext]
structure MASParams (N : ℕ) where
  /-- Diffusion coefficient $\alpha > 0$. -/
  α : ℝ
  /-- Reaction/damping coefficient $\lambda > 0$. -/
  lam : ℝ
  /-- Robin boundary parameter $l > 0$. -/
  l : ℝ
  /-- Distributed boundary control gains $k_i \in (0, l)$. -/
  k : Fin N → ℝ
  /-- Positivity of the diffusion coefficient $\alpha > 0$. -/
  α_pos : 0 < α
  /-- Positivity of the damping rate $\lambda > 0$. -/
  lam_pos : 0 < lam
  /-- Positivity of the Robin boundary parameter $l > 0$. -/
  l_pos : 0 < l
  /-- Positivity of each control gain $k_i > 0$. -/
  k_pos : ∀ i : Fin N, 0 < k i
  /-- Contraction bound $k_i < l$ on each control gain. -/
  k_lt_l : ∀ i : Fin N, k i < l

namespace MASParams

variable {N : ℕ} (P : MASParams N)

/-- The cyclic loop gain product $\mathcal{N} := \frac{\prod_{i=1}^N k_i}{|l|^N}$ from
Theorem 3.2. -/
def calN : ℝ := (∏ i : Fin N, P.k i) / |P.l| ^ N

theorem calN_def : P.calN = (∏ i : Fin N, P.k i) / |P.l| ^ N := by unfold calN; rfl

theorem calN_eq_div_pow : P.calN = (∏ i : Fin N, P.k i) / P.l ^ N := by
  rw [calN, abs_of_pos P.l_pos]

theorem calN_pos : 0 < P.calN := by
  rw [calN_eq_div_pow]
  exact div_pos (Finset.prod_pos fun i _ ↦ P.k_pos i) (pow_pos P.l_pos N)

variable [NeZero N]

theorem shiftAgent_val_lt (i : Fin N) {r : ℕ} (hr : r < N) :
    (shiftAgent i r).val = (i.val + N - r) % N := by
  dsimp [shiftAgent]
  have h1 : i.val + N * (r + 1) - r = (i.val + N - r) + N * r := by
    have : N * (r + 1) = N + N * r := by ring
    omega
  rw [h1, Nat.add_mul_mod_self_left]

theorem prod_shiftAgent_k (i : Fin N) :
    (∏ r ∈ Finset.range N, P.k (shiftAgent i r)) = ∏ j : Fin N, P.k j := by
  have hpos : 0 < N := NeZero.pos N
  have hmod (a : ℕ) (ha : a < N) : (i.val + N - (i.val + N - a) % N) % N = a := by
    have hi := i.isLt
    by_cases hle : a ≤ i.val
    · have h1 : (i.val + N - a) % N = i.val - a := by
        have : i.val + N - a = (i.val - a) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : i.val + N - (i.val - a) = a + N := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · rw [Nat.mod_eq_of_lt (by omega : i.val + N - a < N)]
      have h2 : i.val + N - (i.val + N - a) = a := by omega
      rw [h2, Nat.mod_eq_of_lt ha]
  refine Finset.prod_bij' (fun r _ ↦ shiftAgent i r) (fun j _ ↦ (i.val + N - j.val) % N)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hpos))
    (fun r hr ↦ ?_) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [shiftAgent_val_lt i (Finset.mem_range.mp hr)]
    exact hmod r (Finset.mem_range.mp hr)
  · ext
    rw [shiftAgent_val_lt i (Nat.mod_lt _ hpos)]
    exact hmod j.val j.isLt

private lemma finset_prod_lt_prod {α : Type*} {s : Finset α}
    (hs : s.Nonempty) {f g : α → ℝ} (hf : ∀ a ∈ s, 0 < f a) (hfg : ∀ a ∈ s, f a < g a) :
    ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [hfg a (Finset.mem_singleton_self a)]
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 < f a := hf a (Finset.mem_cons_self a s)
    have hga : 0 < g a := hfa.trans (hfg a (Finset.mem_cons_self a s))
    have hfs : 0 < ∏ x ∈ s, f x :=
      Finset.prod_pos fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
    exact mul_lt_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_cons_of_mem hx))).le hfs hga.le

theorem calN_lt_one : P.calN < 1 := by
  rw [calN_eq_div_pow, div_lt_one (pow_pos P.l_pos N)]
  have hprod : (∏ i : Fin N, P.k i) < ∏ _i : Fin N, P.l :=
    finset_prod_lt_prod Finset.univ_nonempty (fun i _ ↦ P.k_pos i) (fun i _ ↦ P.k_lt_l i)
  simpa using hprod

theorem one_sub_calN_pos : 0 < 1 - P.calN :=
  sub_pos.mpr P.calN_lt_one

/-- The $N$-step cyclic gain sum $\mathcal{M}_i^{\mathrm{cyc}} :=
\sum_{m=0}^{N-1} \frac{\prod_{r=0}^{m-1} k_{i-r}}{l^m}$ arising from $N$ steps of cyclic
substitution in Equation (51). -/
def calMCyclic (i : Fin N) : ℝ :=
  ∑ m ∈ Finset.range N, (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) / P.l ^ m

theorem calMCyclic_def (i : Fin N) :
    P.calMCyclic i =
      ∑ m ∈ Finset.range N, (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) / P.l ^ m := by
  unfold calMCyclic; rfl

/-- The split-sum gain constant
$\mathcal{M}_i := 1 + \sum_{m=1}^{i} \frac{\prod_{r=0}^{m-1} k_{i-r}}{l^m} +
\sum_{m=i+1}^{N-1} \frac{(\prod_{r=0}^{i-1} k_{i-r})(\prod_{s=0}^{m-i-1} k_{N-s})}{l^m}$
as written in Theorem 3.2 (where $1$-based agent index
$i_{\mathrm{paper}} = i.\mathrm{val} + 1$). -/
def calM (i : Fin N) : ℝ :=
  let ip := i.val + 1
  let lastAgent : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  1 + (∑ m ∈ Finset.Icc 1 ip, (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) / P.l ^ m) +
    (∑ m ∈ Finset.Icc (ip + 1) (N - 1),
      ((∏ r ∈ Finset.range ip, P.k (shiftAgent i r)) *
        (∏ s ∈ Finset.range (m - ip), P.k (shiftAgent lastAgent s))) / P.l ^ m)

theorem calM_def (i : Fin N) :
    P.calM i =
      1 + (∑ m ∈ Finset.Icc 1 (i.val + 1),
          (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) / P.l ^ m) +
        (∑ m ∈ Finset.Icc (i.val + 1 + 1) (N - 1),
          ((∏ r ∈ Finset.range (i.val + 1), P.k (shiftAgent i r)) *
            (∏ s ∈ Finset.range (m - (i.val + 1)),
              P.k (shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s))) / P.l ^ m) := by
  unfold calM; rfl

theorem calMCyclic_pos (i : Fin N) : 0 < P.calMCyclic i := by
  apply Finset.sum_pos
  · intro m _
    exact div_pos (Finset.prod_pos fun r _ ↦ P.k_pos _) (pow_pos P.l_pos m)
  · exact ⟨0, Finset.mem_range.mpr (NeZero.pos N)⟩

theorem shiftAgent_add_ip (i : Fin N) (s : ℕ) :
    shiftAgent i (i.val + 1 + s) =
      shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s := by
  rw [shiftAgent_add]
  congr 1
  have hpos : 0 < N := NeZero.pos N
  have hi := i.isLt
  by_cases hlt : i.val + 1 < N
  · ext
    rw [shiftAgent_val_lt i hlt]
    have h1 : i.val + N - (i.val + 1) = N - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (Nat.sub_lt hpos zero_lt_one)]
  · have heq : i.val + 1 = N := by omega
    rw [heq, shiftAgent_self]
    exact Fin.ext (by dsimp; omega)

theorem prod_shiftAgent_split (i : Fin N) {m : ℕ} (hm : i.val + 1 ≤ m) :
    (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) =
      (∏ r ∈ Finset.range (i.val + 1), P.k (shiftAgent i r)) *
        (∏ s ∈ Finset.range (m - (i.val + 1)),
          P.k (shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s)) := by
  have hm_eq : m = (i.val + 1) + (m - (i.val + 1)) := (Nat.add_sub_of_le hm).symm
  conv_lhs => rw [hm_eq, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  rw [shiftAgent_add_ip]

private lemma sum_range_le_add_sum_Icc {M : ℕ} (hM : 0 < M) (p : ℕ)
    {g : ℕ → ℝ} (hg : ∀ m, 0 ≤ g m) :
    ∑ m ∈ Finset.range M, g m ≤
      g 0 + (∑ m ∈ Finset.Icc 1 p, g m) + (∑ m ∈ Finset.Icc (p + 1) (M - 1), g m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Nat.succ_sub_one, Finset.sum_range_succ']
  have hIco : ∑ k ∈ Finset.range n, g (k + 1) = ∑ m ∈ Finset.Icc 1 n, g m :=
    Finset.sum_bij' (fun k _ ↦ k + 1) (fun m _ ↦ m - 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun _ _ ↦ by omega)
      (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
      (fun _ _ ↦ rfl)
  rw [hIco]
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 p ∪ Finset.Icc (p + 1) n := fun m hm ↦ by
    simp only [Finset.mem_union, Finset.mem_Icc] at hm ⊢; omega
  have hdisj : Disjoint (Finset.Icc 1 p) (Finset.Icc (p + 1) n) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hle : ∑ m ∈ Finset.Icc 1 n, g m ≤
      (∑ m ∈ Finset.Icc 1 p, g m) + (∑ m ∈ Finset.Icc (p + 1) n, g m) := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hg m
  linarith

theorem calMCyclic_le_calM (i : Fin N) : P.calMCyclic i ≤ P.calM i := by
  dsimp [calMCyclic, calM]
  let g : ℕ → ℝ := fun m ↦ (∏ r ∈ Finset.range m, P.k (shiftAgent i r)) / P.l ^ m
  have hg : ∀ m, 0 ≤ g m := fun m ↦
    div_nonneg (Finset.prod_nonneg fun _ _ ↦ (P.k_pos _).le) (pow_nonneg P.l_pos.le m)
  have hle := sum_range_le_add_sum_Icc (NeZero.pos N) (i.val + 1) hg
  have hg0 : g 0 = 1 := by simp [g]
  have hsplit :
      (∑ m ∈ Finset.Icc (i.val + 1 + 1) (N - 1), g m) =
      ∑ m ∈ Finset.Icc (i.val + 1 + 1) (N - 1),
        ((∏ r ∈ Finset.range (i.val + 1), P.k (shiftAgent i r)) *
          (∏ s ∈ Finset.range (m - (i.val + 1)),
            P.k (shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s))) / P.l ^ m := by
    apply Finset.sum_congr rfl; intro m hm
    have hm_le : i.val + 1 ≤ m := by simp only [Finset.mem_Icc] at hm; omega
    dsimp [g]; rw [prod_shiftAgent_split P i hm_le]
  linarith

theorem calM_pos (i : Fin N) : 0 < P.calM i :=
  (P.calMCyclic_pos i).trans_le (P.calMCyclic_le_calM i)

/-- The cyclic boundary gain factor $\mathcal{C}_i := \frac{\mathcal{M}_i}{1 - \mathcal{N}}$ from
Theorem 3.2. -/
def calC (i : Fin N) : ℝ := P.calM i / (1 - P.calN)

/-- The tracking gain factor $\widetilde{\mathcal{C}}_i := 1 + \frac{k_i}{l} \mathcal{C}_{i-1}$
from Theorem 3.2. -/
def tildeCalC (i : Fin N) : ℝ := 1 + (P.k i / P.l) * P.calC (prevAgent i)

theorem calC_def (i : Fin N) : P.calC i = P.calM i / (1 - P.calN) := by unfold calC; rfl
theorem tildeCalC_def (i : Fin N) :
    P.tildeCalC i = 1 + (P.k i / P.l) * P.calC (prevAgent i) := by unfold tildeCalC; rfl

theorem calC_pos (i : Fin N) : 0 < P.calC i := div_pos (P.calM_pos i) P.one_sub_calN_pos

theorem one_lt_tildeCalC (i : Fin N) : 1 < P.tildeCalC i := by
  rw [tildeCalC]; linarith [mul_pos (div_pos (P.k_pos i) P.l_pos) (P.calC_pos (prevAgent i))]

theorem tildeCalC_pos (i : Fin N) : 0 < P.tildeCalC i :=
  zero_lt_one.trans (P.one_lt_tildeCalC i)

/-- The auxiliary gain product
$\mathcal{K}_{j,m} := \left(\prod_{r=0}^{j-1} k_{j-r}\right)
\left(\prod_{s=1}^{m-j} k_{N+1-s}\right)$ from Theorem 3.3. -/
def calK (j : Fin N) (m : ℕ) : ℝ :=
  let jp := j.val + 1
  let lastAgent : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  (∏ r ∈ Finset.range jp, P.k (shiftAgent j r)) *
    (∏ s ∈ Finset.range (m - jp), P.k (shiftAgent lastAgent s))

/-- The $N$-step cyclic gain-difference sum
$\mathcal{H}_{i,j}^{\mathrm{cyc}} := \sum_{m=0}^{N-1}
\frac{(\prod_{r=0}^{m-1} k_{j-r}) |k_{i-m} - k_{j-m}|}{l^{m+1}}$ arising from $N$ steps of
cyclic substitution in Equation (57). -/
def calHCyclic (i j : Fin N) : ℝ :=
  ∑ m ∈ Finset.range N,
    ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) *
      |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1)

theorem calHCyclic_def (i j : Fin N) :
    P.calHCyclic i j =
      ∑ m ∈ Finset.range N,
        ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) *
          |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1) := by
  unfold calHCyclic; rfl

/-- The split-sum gain-difference constant $\mathcal{H}_{i,j}$ from Theorem 3.3. -/
def calH (i j : Fin N) : ℝ :=
  let jp := j.val + 1
  |P.k i - P.k j| / P.l +
    (∑ m ∈ Finset.Icc 1 jp,
      ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) *
        |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1)) +
    (∑ m ∈ Finset.Icc (jp + 1) (N - 1),
      (P.calK j m * |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1))

/-- The synchronization coupling constant
$\widetilde{\mathcal{H}}_{i,j} := \frac{k_j \mathcal{H}_{i-1,j-1}}{l(1 - \mathcal{N})} +
\frac{|k_i - k_j|}{l}$ from Theorem 3.3. -/
def tildeCalH (i j : Fin N) : ℝ :=
  (P.k j * P.calH (prevAgent i) (prevAgent j)) / (P.l * (1 - P.calN)) + |P.k i - P.k j| / P.l

theorem calK_def (j : Fin N) (m : ℕ) :
    P.calK j m =
      (∏ r ∈ Finset.range (j.val + 1), P.k (shiftAgent j r)) *
        (∏ s ∈ Finset.range (m - (j.val + 1)),
          P.k (shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s)) := by
  unfold calK; rfl

theorem calH_def (i j : Fin N) :
    P.calH i j =
      |P.k i - P.k j| / P.l +
        (∑ m ∈ Finset.Icc 1 (j.val + 1),
          ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) *
            |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1)) +
        (∑ m ∈ Finset.Icc (j.val + 1 + 1) (N - 1),
          (P.calK j m * |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1)) := by
  unfold calH; rfl

theorem tildeCalH_def (i j : Fin N) :
    P.tildeCalH i j =
      (P.k j * P.calH (prevAgent i) (prevAgent j)) / (P.l * (1 - P.calN)) +
        |P.k i - P.k j| / P.l := by unfold tildeCalH; rfl

theorem calHCyclic_nonneg (i j : Fin N) : 0 ≤ P.calHCyclic i j :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (P.k_pos _).le) (abs_nonneg _))
    (pow_nonneg P.l_pos.le _)

theorem calHCyclic_le_calH (i j : Fin N) : P.calHCyclic i j ≤ P.calH i j := by
  dsimp [calHCyclic, calH, calK]
  let g : ℕ → ℝ := fun m ↦
    ((∏ r ∈ Finset.range m, P.k (shiftAgent j r)) *
      |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1)
  have hg : ∀ m, 0 ≤ g m := fun m ↦
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (P.k_pos _).le) (abs_nonneg _))
      (pow_nonneg P.l_pos.le _)
  have hle := sum_range_le_add_sum_Icc (NeZero.pos N) (j.val + 1) hg
  have hg0 : g 0 = |P.k i - P.k j| / P.l := by simp [g]
  have hsplit :
      (∑ m ∈ Finset.Icc (j.val + 1 + 1) (N - 1), g m) =
      ∑ m ∈ Finset.Icc (j.val + 1 + 1) (N - 1),
        (((∏ r ∈ Finset.range (j.val + 1), P.k (shiftAgent j r)) *
          (∏ s ∈ Finset.range (m - (j.val + 1)),
            P.k (shiftAgent ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ s))) *
          |P.k (shiftAgent i m) - P.k (shiftAgent j m)|) / P.l ^ (m + 1) := by
    apply Finset.sum_congr rfl; intro m hm
    have hm_le : j.val + 1 ≤ m := by simp only [Finset.mem_Icc] at hm; omega
    dsimp [g]; rw [prod_shiftAgent_split P j hm_le]
  linarith

theorem calH_nonneg (i j : Fin N) : 0 ≤ P.calH i j :=
  (P.calHCyclic_nonneg i j).trans (P.calHCyclic_le_calH i j)

theorem tildeCalH_nonneg (i j : Fin N) : 0 ≤ P.tildeCalH i j := by
  rw [tildeCalH]
  exact add_nonneg
    (div_nonneg (mul_nonneg (P.k_pos j).le (P.calH_nonneg _ _))
      (mul_nonneg P.l_pos.le P.one_sub_calN_pos.le))
    (div_nonneg (abs_nonneg _) P.l_pos.le)

@[simp] theorem calH_self (i : Fin N) : P.calH i i = 0 := by dsimp [calH]; simp
@[simp] theorem tildeCalH_self (i : Fin N) : P.tildeCalH i i = 0 := by simp [tildeCalH]

theorem calH_eq_zero_of_uniform {k₀ : ℝ} (hk : ∀ r : Fin N, P.k r = k₀) (i j : Fin N) :
    P.calH i j = 0 := by dsimp [calH]; simp [hk]

theorem tildeCalH_eq_zero_of_uniform {k₀ : ℝ} (hk : ∀ r : Fin N, P.k r = k₀) (i j : Fin N) :
    P.tildeCalH i j = 0 := by simp [tildeCalH, calH_eq_zero_of_uniform P hk, hk]

end MASParams

/-! ### Section 3: Max-over-agents operators -/

/-- Maximum over all agents $i \in \{1, \dots, N\}$ of a real-valued quantity $g(i)$. -/
def maxAgent {N : ℕ} [NeZero N] (g : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty g

/-- Maximum over all agent pairs $(i, j) \in \{1, \dots, N\}^2$ of a real-valued quantity
$g(i, j)$. -/
def maxAgentPair {N : ℕ} [NeZero N] (g : Fin N → Fin N → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
    (fun p : Fin N × Fin N ↦ g p.1 p.2)

theorem maxAgent_def {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    maxAgent g = Finset.univ.sup' Finset.univ_nonempty g := by unfold maxAgent; rfl

theorem maxAgentPair_def {N : ℕ} [NeZero N] (g : Fin N → Fin N → ℝ) :
    maxAgentPair g = (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ g p.1 p.2) := by unfold maxAgentPair; rfl

theorem le_maxAgent {N : ℕ} [NeZero N] (g : Fin N → ℝ) (i : Fin N) : g i ≤ maxAgent g :=
  Finset.le_sup' g (Finset.mem_univ i)

theorem maxAgent_le {N : ℕ} [NeZero N] {g : Fin N → ℝ} {M : ℝ} (h : ∀ i : Fin N, g i ≤ M) :
    maxAgent g ≤ M :=
  Finset.sup'_le Finset.univ_nonempty g fun i _ ↦ h i

theorem maxAgent_nonneg {N : ℕ} [NeZero N] {g : Fin N → ℝ} (h : ∀ i : Fin N, 0 ≤ g i) :
    0 ≤ maxAgent g :=
  (h ⟨0, NeZero.pos N⟩).trans (le_maxAgent g _)

theorem le_maxAgentPair {N : ℕ} [NeZero N] (g : Fin N → Fin N → ℝ) (i j : Fin N) :
    g i j ≤ maxAgentPair g :=
  Finset.le_sup' (fun p : Fin N × Fin N ↦ g p.1 p.2) (Finset.mem_univ (i, j))

theorem maxAgentPair_le {N : ℕ} [NeZero N] {g : Fin N → Fin N → ℝ} {M : ℝ}
    (h : ∀ i j : Fin N, g i j ≤ M) : maxAgentPair g ≤ M :=
  Finset.sup'_le Finset.univ_nonempty (fun p : Fin N × Fin N ↦ g p.1 p.2) fun p _ ↦ h p.1 p.2

theorem maxAgentPair_nonneg {N : ℕ} [NeZero N] {g : Fin N → Fin N → ℝ}
    (h : ∀ i j : Fin N, 0 ≤ g i j) : 0 ≤ maxAgentPair g :=
  (h ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩).trans (le_maxAgentPair g _ _)

attribute [nolint defsWithUnderscore]
  qTau qBarTau qInfty qBarInfty normC01 normC0T normCQt
  prevAgent nextAgent shiftAgent
  MASParams.α MASParams.lam MASParams.l MASParams.k
  MASParams.calN MASParams.calMCyclic MASParams.calM MASParams.calC MASParams.tildeCalC
  MASParams.calK MASParams.calHCyclic MASParams.calH MASParams.tildeCalH
  maxAgent maxAgentPair

end Papers.arxiv_2605_19992

end
