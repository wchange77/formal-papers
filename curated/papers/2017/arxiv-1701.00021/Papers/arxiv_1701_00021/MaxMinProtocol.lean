module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mangal Prakash, Saurav Talukdar, Sandeep
   Attree, Vikas Yadav, Murti V. Salapaka, "Distributed Finite-Time Termination of Consensus in the
   Presence of Delays", arXiv:1701.00021 (v1), https://arxiv.org/abs/1701.00021. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00021.Defs

/-!
# Finite-Time Convergence of Maximum and Minimum Consensus Protocols

This module formalizes the monotonicity, invariance, and finite-time exact convergence of the
Maximum Consensus Protocol (`MXP`) and Minimum Consensus Protocol (`MNP`), together with the
reset-epoch evaluation identities for Algorithm 1, from Section 3.A and Section 3.B of Prakash,
Talukdar, Attree, Yadav, and Salapaka (`arXiv:1701.00021v1`).

## Main declarations
- `Papers.arxiv_1701_00021.mxpSeq_le_mxpInitMax`, `mxpSeq_mono_time`, `mxpSeq_adj_epoch_step`:
  upper-bound, time-monotonicity, and single-hop epoch propagation for `MXP`.
- `Papers.arxiv_1701_00021.mnpInitMin_le_mnpSeq`, `mnpSeq_anti_time`, `mnpSeq_adj_epoch_step`:
  lower-bound, time-antitonicity, and single-hop epoch propagation for `MNP`.
- `Papers.arxiv_1701_00021.lemma_3_4_a`, `lemma_3_4_b`, `lemma_3_4_c`: invariance of the
  global network maximum/minimum and persistence at attaining vertices (Lemma 3.4).
- `Papers.arxiv_1701_00021.lemma_3_5_a`, `lemma_3_5_b`: finite-time exact convergence of `MXP`
  and `MNP` across a strongly connected digraph within $D(1 + \bar{\tau})$ steps (Lemma 3.5).
- `Papers.arxiv_1701_00021.algo1EpochMax_eq_horizonMax`, `algo1EpochMin_eq_horizonMin`,
  `algo1EpochSpread_eq_sub`: exact recovery of global horizon extrema $M(j T^*)$, $m(j T^*)$, and
  horizon spread $M(j T^*) - m(j T^*)$ at each horizon-initialized Algorithm 1 reset epoch,
  alongside `algo1InstantEpochMax_eq_netMax`, `algo1InstantEpochMin_eq_netMin`, and
  `algo1InstantEpochSpread_eq_sub` for literal instantaneous resets (Section 3.B).

## Source correspondence
- Section 3.A, Equations (9)–(12), Lemma 3.4, Lemma 3.5 (`arXiv:1701.00021v1`, pp. 4–5).
- Section 3.B, Algorithm 1 epoch evaluations $\bar{\alpha}(j)$, $\underline{\alpha}(j)$,
  $\beta(j)$ (`arXiv:1701.00021v1`, p. 5).
-/

public section

namespace Papers.arxiv_1701_00021

section EpochMonotonicity

variable {V : Type*}

private lemma not_dvd_epoch_offset (e τbar r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ τbar) :
    ¬ (τbar + 1) ∣ (e * (τbar + 1) + r) := by
  rintro ⟨k, hk⟩
  rcases le_or_gt k e with hle | hgt
  · have hmul : (τbar + 1) * k ≤ (τbar + 1) * e := Nat.mul_le_mul_left (τbar + 1) hle
    have hcomm : e * (τbar + 1) = (τbar + 1) * e := Nat.mul_comm e (τbar + 1)
    omega
  · have hsucc : e + 1 ≤ k := hgt
    have hmul : (τbar + 1) * (e + 1) ≤ (τbar + 1) * k := Nat.mul_le_mul_left (τbar + 1) hsucc
    have hexp : (τbar + 1) * (e + 1) = e * (τbar + 1) + τbar + 1 := by ring
    omega

/-- Every `MXP` iterate is bounded above by the initial network maximum $\tilde{z}$. -/
theorem mxpSeq_le_mxpInitMax [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (t : ℕ) (m : V) :
    mxpSeq G τbar z0 t m ≤ mxpInitMax z0 := by
  induction t generalizing m with
  | zero =>
    rw [mxpSeq_zero]
    exact le_mxpInitMax z0 m
  | succ t ih =>
    rw [mxpSeq_succ]
    split_ifs
    · rw [Finset.sup'_le_iff]
      intro j _
      exact ih j
    · exact ih m

/-- Single-step monotonicity of `MXP`: $z_m(t) \le z_m(t + 1)$ for every vertex $m$. -/
theorem mxpSeq_le_succ [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (t : ℕ) (m : V) :
    mxpSeq G τbar z0 t m ≤ mxpSeq G τbar z0 (t + 1) m := by
  rw [mxpSeq_succ]
  split_ifs
  · exact Finset.le_sup' (fun j ↦ mxpSeq G τbar z0 t j) (self_mem_closedInNeighbors G m)
  · exact le_rfl

/-- Time monotonicity of `MXP`: $z_m(t_1) \le z_m(t_2)$ whenever $t_1 \le t_2$. -/
theorem mxpSeq_mono_time [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (m : V) :
    mxpSeq G τbar z0 t₁ m ≤ mxpSeq G τbar z0 t₂ m := by
  induction ht with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (mxpSeq_le_succ G τbar z0 _ m)

/-- Within each epoch of length $\tilde{T} = \bar{\tau} + 1$, `MXP` holds node values constant:
$z_m(e(\bar{\tau} + 1) + r) = z_m(e(\bar{\tau} + 1))$ for all $0 \le r \le \bar{\tau}$. -/
theorem mxpSeq_epoch_hold [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (e : ℕ) {r : ℕ} (hr : r ≤ τbar) (m : V) :
    mxpSeq G τbar z0 (e * (τbar + 1) + r) m = mxpSeq G τbar z0 (e * (τbar + 1)) m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsucc : e * (τbar + 1) + (r + 1) = (e * (τbar + 1) + r) + 1 := by omega
    have hndvd : ¬ (τbar + 1) ∣ (e * (τbar + 1) + r + 1) := by
      rw [← hsucc]
      exact not_dvd_epoch_offset e τbar (r + 1) (by omega) hr
    rw [hsucc, mxpSeq_succ]
    rw [ite_eq_right_iff.mpr (fun hdvd ↦ absurd hdvd hndvd), ih (by omega)]

/-- Single-hop epoch propagation for `MXP`: if $(w, u)$ is a directed edge from $u$ to $w$
(`G.Adj u w`), then $z_u(e(\bar{\tau} + 1)) \le z_w((e + 1)(\bar{\tau} + 1))$. -/
theorem mxpSeq_adj_epoch_step [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) {u w : V} (hadj : G.Adj u w) (e : ℕ) :
    mxpSeq G τbar z0 (e * (τbar + 1)) u ≤ mxpSeq G τbar z0 ((e + 1) * (τbar + 1)) w := by
  have hdvd : (τbar + 1) ∣ ((e * (τbar + 1) + τbar) + 1) := by
    refine ⟨e + 1, ?_⟩
    ring
  calc
    mxpSeq G τbar z0 (e * (τbar + 1)) u
      = mxpSeq G τbar z0 (e * (τbar + 1) + τbar) u :=
        (mxpSeq_epoch_hold G τbar z0 e le_rfl u).symm
    _ ≤ (closedInNeighbors G w).sup' (closedInNeighbors_nonempty G w)
          (fun j ↦ mxpSeq G τbar z0 (e * (τbar + 1) + τbar) j) :=
        Finset.le_sup' (fun j ↦ mxpSeq G τbar z0 (e * (τbar + 1) + τbar) j)
          (mem_closedInNeighbors_iff.mpr (Or.inl hadj))
    _ = mxpSeq G τbar z0 ((e * (τbar + 1) + τbar) + 1) w := by
        rw [mxpSeq_succ, ite_eq_left_iff.mpr (fun hndvd ↦ absurd hdvd hndvd)]
    _ = mxpSeq G τbar z0 ((e + 1) * (τbar + 1)) w := by
        congr 1
        ring

/-- Every `MNP` iterate is bounded below by the initial network minimum $\tilde{y}$. -/
theorem mnpInitMin_le_mnpSeq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (t : ℕ) (m : V) :
    mnpInitMin y0 ≤ mnpSeq G τbar y0 t m := by
  induction t generalizing m with
  | zero =>
    rw [mnpSeq_zero]
    exact mnpInitMin_le y0 m
  | succ t ih =>
    rw [mnpSeq_succ]
    split_ifs
    · rw [Finset.le_inf'_iff]
      intro j _
      exact ih j
    · exact ih m

/-- Single-step antitonicity of `MNP`: $y_m(t + 1) \le y_m(t)$ for every vertex $m$. -/
theorem mnpSeq_succ_le [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (t : ℕ) (m : V) :
    mnpSeq G τbar y0 (t + 1) m ≤ mnpSeq G τbar y0 t m := by
  rw [mnpSeq_succ]
  split_ifs
  · exact Finset.inf'_le (fun j ↦ mnpSeq G τbar y0 t j) (self_mem_closedInNeighbors G m)
  · exact le_rfl

/-- Time antitonicity of `MNP`: $y_m(t_2) \le y_m(t_1)$ whenever $t_1 \le t_2$. -/
theorem mnpSeq_anti_time [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (m : V) :
    mnpSeq G τbar y0 t₂ m ≤ mnpSeq G τbar y0 t₁ m := by
  induction ht with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (mnpSeq_succ_le G τbar y0 _ m) ih

/-- Within each epoch of length $\tilde{T} = \bar{\tau} + 1$, `MNP` holds node values constant:
$y_m(e(\bar{\tau} + 1) + r) = y_m(e(\bar{\tau} + 1))$ for all $0 \le r \le \bar{\tau}$. -/
theorem mnpSeq_epoch_hold [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (e : ℕ) {r : ℕ} (hr : r ≤ τbar) (m : V) :
    mnpSeq G τbar y0 (e * (τbar + 1) + r) m = mnpSeq G τbar y0 (e * (τbar + 1)) m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsucc : e * (τbar + 1) + (r + 1) = (e * (τbar + 1) + r) + 1 := by omega
    have hndvd : ¬ (τbar + 1) ∣ (e * (τbar + 1) + r + 1) := by
      rw [← hsucc]
      exact not_dvd_epoch_offset e τbar (r + 1) (by omega) hr
    rw [hsucc, mnpSeq_succ]
    rw [ite_eq_right_iff.mpr (fun hdvd ↦ absurd hdvd hndvd), ih (by omega)]

/-- Single-hop epoch propagation for `MNP`: if $(w, u)$ is a directed edge from $u$ to $w$
(`G.Adj u w`), then $y_w((e + 1)(\bar{\tau} + 1)) \le y_u(e(\bar{\tau} + 1))$. -/
theorem mnpSeq_adj_epoch_step [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) {u w : V} (hadj : G.Adj u w) (e : ℕ) :
    mnpSeq G τbar y0 ((e + 1) * (τbar + 1)) w ≤ mnpSeq G τbar y0 (e * (τbar + 1)) u := by
  have hdvd : (τbar + 1) ∣ ((e * (τbar + 1) + τbar) + 1) := by
    refine ⟨e + 1, ?_⟩
    ring
  calc
    mnpSeq G τbar y0 ((e + 1) * (τbar + 1)) w
      = mnpSeq G τbar y0 ((e * (τbar + 1) + τbar) + 1) w := by
        congr 1
        ring
    _ = (closedInNeighbors G w).inf' (closedInNeighbors_nonempty G w)
          (fun j ↦ mnpSeq G τbar y0 (e * (τbar + 1) + τbar) j) := by
        rw [mnpSeq_succ, ite_eq_left_iff.mpr (fun hndvd ↦ absurd hdvd hndvd)]
    _ ≤ mnpSeq G τbar y0 (e * (τbar + 1) + τbar) u :=
        Finset.inf'_le (fun j ↦ mnpSeq G τbar y0 (e * (τbar + 1) + τbar) j)
          (mem_closedInNeighbors_iff.mpr (Or.inl hadj))
    _ = mnpSeq G τbar y0 (e * (τbar + 1)) u :=
        mnpSeq_epoch_hold G τbar y0 e le_rfl u

end EpochMonotonicity

section Lemma34And35

variable {V : Type*}

/-- Invariance of the network-wide maximum under `MXP`: for every step $k' \ge 0$,
the maximum over all nodes equals $\tilde{z} = \max_{i \in V} z_0(i)$. -/
theorem lemma_3_4_a_mxp [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) (k' : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (mxpSeq G τbar z0 k') = mxpInitMax z0 := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact mxpSeq_le_mxpInitMax G τbar z0 k' i
  · obtain ⟨i₀, hi₀⟩ := exists_eq_mxpInitMax z0
    calc
      mxpInitMax z0 = z0 i₀ := hi₀.symm
      _ = mxpSeq G τbar z0 0 i₀ := (mxpSeq_zero G τbar z0 i₀).symm
      _ ≤ mxpSeq G τbar z0 k' i₀ := mxpSeq_mono_time G τbar z0 (Nat.zero_le k') i₀
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (mxpSeq G τbar z0 k') :=
          Finset.le_sup' (mxpSeq G τbar z0 k') (Finset.mem_univ i₀)

/-- Invariance of the network-wide minimum under `MNP`: for every step $k' \ge 0$,
the minimum over all nodes equals $\tilde{y} = \min_{i \in V} y_0(i)$. -/
theorem lemma_3_4_a_mnp [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) (k' : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (mnpSeq G τbar y0 k') = mnpInitMin y0 := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := exists_eq_mnpInitMin y0
    calc
      Finset.univ.inf' Finset.univ_nonempty (mnpSeq G τbar y0 k')
        ≤ mnpSeq G τbar y0 k' i₀ :=
          Finset.inf'_le (mnpSeq G τbar y0 k') (Finset.mem_univ i₀)
      _ ≤ mnpSeq G τbar y0 0 i₀ := mnpSeq_anti_time G τbar y0 (Nat.zero_le k') i₀
      _ = y0 i₀ := mnpSeq_zero G τbar y0 i₀
      _ = mnpInitMin y0 := hi₀
  · rw [Finset.le_inf'_iff]
    intro i _
    exact mnpInitMin_le_mnpSeq G τbar y0 k' i

/-- Joint invariance of network extrema: for every step $k' \ge 0$, the network maximum of
`MXP` equals $\tilde{z}$ and the network minimum of `MNP` equals $\tilde{y}$. -/
theorem lemma_3_4_a [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (z0 y0 : V → ℝ) (k' : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (mxpSeq G τbar z0 k') = mxpInitMax z0 ∧
      Finset.univ.inf' Finset.univ_nonempty (mnpSeq G τbar y0 k') = mnpInitMin y0 :=
  ⟨lemma_3_4_a_mxp G τbar z0 k', lemma_3_4_a_mnp G τbar y0 k'⟩

/-- Persistence of the global maximum at an attaining vertex: once $z_j(k) = \tilde{z}$ under
`MXP`, node $j$ retains $\tilde{z}$ for all subsequent steps $k' \ge k$. -/
theorem lemma_3_4_b [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) {k k' : ℕ} {j : V}
    (hk : mxpSeq G τbar z0 k j = mxpInitMax z0) (hkk' : k ≤ k') :
    mxpSeq G τbar z0 k' j = mxpInitMax z0 :=
  le_antisymm (mxpSeq_le_mxpInitMax G τbar z0 k' j)
    (hk ▸ mxpSeq_mono_time G τbar z0 hkk' j)

/-- Persistence of the global minimum at an attaining vertex: once $y_{j'}(k) = \tilde{y}$ under
`MNP`, node $j'$ retains $\tilde{y}$ for all subsequent steps $k' \ge k$. -/
theorem lemma_3_4_c [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) {k k' : ℕ} {j' : V}
    (hk : mnpSeq G τbar y0 k j' = mnpInitMin y0) (hkk' : k ≤ k') :
    mnpSeq G τbar y0 k' j' = mnpInitMin y0 :=
  le_antisymm (hk ▸ mnpSeq_anti_time G τbar y0 hkk' j')
    (mnpInitMin_le_mnpSeq G τbar y0 k' j')

private theorem mxpSeq_walk_epoch_step [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (z0 : V → ℝ) {u w : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (e : ℕ) :
    mxpSeq G τbar z0 (e * (τbar + 1)) u ≤
      mxpSeq G τbar z0 ((e + TauCeti.ArrowWalk.length p) * (τbar + 1)) w := by
  induction p with
  | nil =>
    simp
  | cons q hadj ih =>
    exact le_trans ih
      (mxpSeq_adj_epoch_step G τbar z0 hadj.down (e + TauCeti.ArrowWalk.length q))

private theorem mnpSeq_walk_epoch_step [Fintype V] [DecidableEq V]
    (G : Digraph V) (τbar : ℕ) (y0 : V → ℝ) {u w : V}
    (p : TauCeti.ArrowWalk G.AdjHom u w) (e : ℕ) :
    mnpSeq G τbar y0 ((e + TauCeti.ArrowWalk.length p) * (τbar + 1)) w ≤
      mnpSeq G τbar y0 (e * (τbar + 1)) u := by
  induction p with
  | nil =>
    simp
  | cons q hadj ih =>
    exact le_trans
      (mnpSeq_adj_epoch_step G τbar y0 hadj.down (e + TauCeti.ArrowWalk.length q)) ih

/-- Finite-time exact convergence of `MXP`: on a strongly connected digraph $G$ of diameter $D$,
every vertex holds $\max_{j \in V} z_0(j)$ for all $k \ge D(1 + \bar{\tau})$. -/
theorem lemma_3_5_a [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (z0 : V → ℝ)
    {k : ℕ} (hk : G.diam * (1 + τbar) ≤ k) (m : V) :
    mxpSeq G τbar z0 k m = mxpInitMax z0 := by
  obtain ⟨π₁, hπ₁⟩ := exists_eq_mxpInitMax z0
  obtain ⟨p, _, hp_len⟩ := hG.exists_isPath_length_eq_dist π₁ m
  have hd : p.length ≤ G.diam := hp_len ▸ hG.dist_le_diam π₁ m
  have hmul : p.length * (τbar + 1) ≤ G.diam * (1 + τbar) := by
    rw [Nat.add_comm 1 τbar]
    exact Nat.mul_le_mul_right (τbar + 1) hd
  refine le_antisymm (mxpSeq_le_mxpInitMax G τbar z0 k m) ?_
  calc
    mxpInitMax z0 = z0 π₁ := hπ₁.symm
    _ = mxpSeq G τbar z0 (0 * (τbar + 1)) π₁ := by simp
    _ ≤ mxpSeq G τbar z0 ((0 + p.length) * (τbar + 1)) m :=
        mxpSeq_walk_epoch_step G τbar z0 p 0
    _ ≤ mxpSeq G τbar z0 k m :=
        mxpSeq_mono_time G τbar z0 (by simpa using le_trans hmul hk) m

/-- Finite-time exact convergence of `MNP`: on a strongly connected digraph $G$ of diameter $D$,
every vertex holds $\min_{j \in V} y_0(j)$ for all $k \ge D(1 + \bar{\tau})$. -/
theorem lemma_3_5_b [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (y0 : V → ℝ)
    {k : ℕ} (hk : G.diam * (1 + τbar) ≤ k) (m : V) :
    mnpSeq G τbar y0 k m = mnpInitMin y0 := by
  obtain ⟨π₁, hπ₁⟩ := exists_eq_mnpInitMin y0
  obtain ⟨p, _, hp_len⟩ := hG.exists_isPath_length_eq_dist π₁ m
  have hd : p.length ≤ G.diam := hp_len ▸ hG.dist_le_diam π₁ m
  have hmul : p.length * (τbar + 1) ≤ G.diam * (1 + τbar) := by
    rw [Nat.add_comm 1 τbar]
    exact Nat.mul_le_mul_right (τbar + 1) hd
  refine le_antisymm ?_ (mnpInitMin_le_mnpSeq G τbar y0 k m)
  calc
    mnpSeq G τbar y0 k m
      ≤ mnpSeq G τbar y0 ((0 + p.length) * (τbar + 1)) m :=
        mnpSeq_anti_time G τbar y0 (by simpa using le_trans hmul hk) m
    _ ≤ mnpSeq G τbar y0 (0 * (τbar + 1)) π₁ :=
        mnpSeq_walk_epoch_step G τbar y0 p 0
    _ = y0 π₁ := by simp
    _ = mnpInitMin y0 := hπ₁

end Lemma34And35

section Algo1EpochEvaluation

variable {V : Type*}

private lemma mxpInitMax_slice_eq_netMax [Fintype V] [Nonempty V]
    (x : ℤ → V → ℝ) (t : ℕ) :
    mxpInitMax (fun v ↦ x (t : ℤ) v) = netMax x t := by
  apply le_antisymm
  · rw [mxpInitMax_le_iff]
    intro i
    exact le_netMax x t i
  · rw [netMax_le_iff]
    intro i
    exact le_mxpInitMax (fun v ↦ x (t : ℤ) v) i

private lemma mnpInitMin_slice_eq_netMin [Fintype V] [Nonempty V]
    (x : ℤ → V → ℝ) (t : ℕ) :
    mnpInitMin (fun v ↦ x (t : ℤ) v) = netMin x t := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := exists_eq_netMin x t
    exact le_trans (mnpInitMin_le (fun v ↦ x (t : ℤ) v) i₀) (le_of_eq hi₀)
  · rw [le_mnpInitMin_iff]
    intro i
    exact netMin_le x t i

/-- At the end of reset epoch $j$, the horizon-initialized upper max-consensus estimate
$\bar{\alpha}(j)$ equals the global horizon maximum $M(j T^*)$ at the start of epoch $j$. -/
theorem algo1EpochMax_eq_horizonMax [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochMax G τbar x j = horizonMax τbar x (j * horizonPeriod G τbar) := by
  have hper : G.diam * (1 + τbar) ≤ horizonPeriod G τbar := by
    rw [horizonPeriod_def]
    exact Nat.le_add_right _ _
  rw [algo1EpochMax_def]
  have hconst :
      Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ mxpSeq G τbar (localHorizonMax G τbar x (j * horizonPeriod G τbar))
            (horizonPeriod G τbar) i) =
        mxpInitMax (localHorizonMax G τbar x (j * horizonPeriod G τbar)) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact le_of_eq (lemma_3_5_a hG τbar _ hper i)
    · calc
        mxpInitMax (localHorizonMax G τbar x (j * horizonPeriod G τbar))
          = mxpSeq G τbar (localHorizonMax G τbar x (j * horizonPeriod G τbar))
              (horizonPeriod G τbar) (Classical.arbitrary V) :=
            (lemma_3_5_a hG τbar _ hper (Classical.arbitrary V)).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ mxpSeq G τbar (localHorizonMax G τbar x (j * horizonPeriod G τbar))
                (horizonPeriod G τbar) i) :=
            Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary V))
  rw [hconst, mxpInitMax_def, sup'_localHorizonMax_eq_horizonMax]

/-- At the end of reset epoch $j$, the horizon-initialized lower min-consensus estimate
$\underline{\alpha}(j)$ equals the global horizon minimum $m(j T^*)$ at the start of epoch $j$. -/
theorem algo1EpochMin_eq_horizonMin [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochMin G τbar x j = horizonMin τbar x (j * horizonPeriod G τbar) := by
  have hper : G.diam * (1 + τbar) ≤ horizonPeriod G τbar := by
    rw [horizonPeriod_def]
    exact Nat.le_add_right _ _
  rw [algo1EpochMin_def]
  have hconst :
      Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ mnpSeq G τbar (localHorizonMin G τbar x (j * horizonPeriod G τbar))
            (horizonPeriod G τbar) i) =
        mnpInitMin (localHorizonMin G τbar x (j * horizonPeriod G τbar)) := by
    apply le_antisymm
    · calc
        Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ mnpSeq G τbar (localHorizonMin G τbar x (j * horizonPeriod G τbar))
              (horizonPeriod G τbar) i)
          ≤ mnpSeq G τbar (localHorizonMin G τbar x (j * horizonPeriod G τbar))
              (horizonPeriod G τbar) (Classical.arbitrary V) :=
            Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary V))
        _ = mnpInitMin (localHorizonMin G τbar x (j * horizonPeriod G τbar)) :=
            lemma_3_5_b hG τbar _ hper (Classical.arbitrary V)
    · rw [Finset.le_inf'_iff]
      intro i _
      exact le_of_eq (lemma_3_5_b hG τbar _ hper i).symm
  rw [hconst, mnpInitMin_def, inf'_localHorizonMin_eq_horizonMin]

/-- At the end of reset epoch $j$, the horizon-initialized max-min spread
$\beta(j) = \bar{\alpha}(j) - \underline{\alpha}(j)$ equals the global horizon spread
$M(j T^*) - m(j T^*)$. -/
theorem algo1EpochSpread_eq_sub [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1EpochSpread G τbar x j =
      horizonMax τbar x (j * horizonPeriod G τbar) -
        horizonMin τbar x (j * horizonPeriod G τbar) := by
  rw [algo1EpochSpread_def, algo1EpochMax_eq_horizonMax hG τbar x j,
    algo1EpochMin_eq_horizonMin hG τbar x j]

/-- At the end of reset epoch $j$, the literal instantaneous-reset upper max-consensus estimate
equals the instantaneous network maximum $\max x(j T^*)$ at the start of epoch $j$. -/
theorem algo1InstantEpochMax_eq_netMax [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochMax G τbar x j = netMax x (j * horizonPeriod G τbar) := by
  have hper : G.diam * (1 + τbar) ≤ horizonPeriod G τbar := by
    rw [horizonPeriod_def]
    exact Nat.le_add_right _ _
  rw [algo1InstantEpochMax_def]
  have hconst :
      Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ mxpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
            (horizonPeriod G τbar) i) =
        mxpInitMax (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact le_of_eq (lemma_3_5_a hG τbar _ hper i)
    · calc
        mxpInitMax (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
          = mxpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
              (horizonPeriod G τbar) (Classical.arbitrary V) :=
            (lemma_3_5_a hG τbar _ hper (Classical.arbitrary V)).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ mxpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
                (horizonPeriod G τbar) i) :=
            Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary V))
  rw [hconst, mxpInitMax_slice_eq_netMax]

/-- At the end of reset epoch $j$, the literal instantaneous-reset lower min-consensus estimate
equals the instantaneous network minimum $\min x(j T^*)$ at the start of epoch $j$. -/
theorem algo1InstantEpochMin_eq_netMin [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochMin G τbar x j = netMin x (j * horizonPeriod G τbar) := by
  have hper : G.diam * (1 + τbar) ≤ horizonPeriod G τbar := by
    rw [horizonPeriod_def]
    exact Nat.le_add_right _ _
  rw [algo1InstantEpochMin_def]
  have hconst :
      Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ mnpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
            (horizonPeriod G τbar) i) =
        mnpInitMin (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v) := by
    apply le_antisymm
    · calc
        Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ mnpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
              (horizonPeriod G τbar) i)
          ≤ mnpSeq G τbar (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v)
              (horizonPeriod G τbar) (Classical.arbitrary V) :=
            Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary V))
        _ = mnpInitMin (fun v ↦ x ((j * horizonPeriod G τbar : ℕ) : ℤ) v) :=
            lemma_3_5_b hG τbar _ hper (Classical.arbitrary V)
    · rw [Finset.le_inf'_iff]
      intro i _
      exact le_of_eq (lemma_3_5_b hG τbar _ hper i).symm
  rw [hconst, mnpInitMin_slice_eq_netMin]

/-- At the end of reset epoch $j$, the literal instantaneous-reset max-min spread equals
$\max x(j T^*) - \min x(j T^*)$. -/
theorem algo1InstantEpochSpread_eq_sub [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) (τbar : ℕ) (x : ℤ → V → ℝ) (j : ℕ) :
    algo1InstantEpochSpread G τbar x j =
      netMax x (j * horizonPeriod G τbar) - netMin x (j * horizonPeriod G τbar) := by
  rw [algo1InstantEpochSpread_def, algo1InstantEpochMax_eq_netMax hG τbar x j,
    algo1InstantEpochMin_eq_netMin hG τbar x j]

end Algo1EpochEvaluation

end Papers.arxiv_1701_00021
