module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Wang, "Bidirectional Piggybacking Design
   for Systematic Nodes with Sub-Packetization $l=2$", arXiv:2502.07368 (v1),
   https://arxiv.org/abs/2502.07368. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07368.Defs

/-!
# Repair Bandwidth Analysis and Linear Exact Repair of Systematic Nodes

This module formalizes Section II.B, Section II.C, and Section V.A of Ke Wang, *"Bidirectional
Piggybacking Design for Systematic Nodes with Sub-Packetization $l=2$"* (`arXiv:2502.07368v1`):

* Per-node systematic repair bandwidth $\gamma_i$ (`nodeRepairBandwidth`), the first-half and
  second-half repair bandwidth sums (`firstHalfRepairBandwidth`, `secondHalfRepairBandwidth`),
  the total repair bandwidth (`totalRepairBandwidth`), the average repair bandwidth $\gamma$
  (`avgRepairBandwidth`), and the average repair bandwidth ratio $\rho = \gamma / (2k)$
  (`avgRepairBandwidthRatio`).
* Closed-form evaluations of Equations (1) and (2) (`firstHalfRepairBandwidth_eq`,
  `secondHalfRepairBandwidth_eq`, `totalRepairBandwidth_eq`) and Theorem 1
  (`avgRepairBandwidthRatio_eq`).
* Explicit linear exact repair schemes (`TauCeti.HasLinearRepair`) for every systematic node
  $\text{Fin.castAdd } r \, i_0$ of `bpdArrayCode P (canonicalBPDSchedule k r) lam` from all
  remaining $n - 1$ helper nodes achieving total download bandwidth $\gamma_{i_0}$
  (`hasLinearRepair_bpdArrayCode_systematic`, `hasLinearRepair_systematic_node`).
* Concrete evaluations for Example 1 ($(9, 6; 2)$ code) and Section V.A Table III comparisons
  ($(9, 6; 2)$, $(11, 8; 2)$, $(12, 8; 2)$, and $(14, 10; 2)$).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_07368

/-! ### 1. Systematic node repair bandwidth and Theorem 1 -/

/-- Repair bandwidth $\gamma_i$ (in field symbols) required to repair systematic node
$i \in \text{Fin } k$ under the bidirectional piggybacking design of Section II.A–II.C:
* if $i < \alpha_1$, then $\gamma_i = k + \text{evenPartSize } \alpha_1 \, (r - 1) \, i$
  (equal to $k + u_1$ for the first $(r - 1 - v_1) u_1$ nodes and $k + u_1 + 1$ for the remaining
  $v_1 (u_1 + 1)$ nodes of the first half);
* if $\alpha_1 \le i$, then
  $\gamma_i = k + \text{evenPartSize } \alpha_2 \, (r - 1) \, (i - \alpha_1)$
  (equal to $k + u_2$ for the first $(r - 1 - v_2) u_2$ nodes and $k + u_2 + 1$ for the remaining
  $v_2 (u_2 + 1)$ nodes of the second half). -/
def nodeRepairBandwidth (k r : ℕ) (i : Fin k) : ℕ :=
  if i.1 < alpha1 k then
    k + evenPartSize (alpha1 k) (r - 1) i.1
  else
    k + evenPartSize (alpha2 k) (r - 1) (i.1 - alpha1 k)

@[simp]
theorem nodeRepairBandwidth_of_lt {k r : ℕ} {i : Fin k} (hi : i.1 < alpha1 k) :
    nodeRepairBandwidth k r i = k + evenPartSize (alpha1 k) (r - 1) i.1 := by
  simp [nodeRepairBandwidth, hi]

@[simp]
theorem nodeRepairBandwidth_of_ge {k r : ℕ} {i : Fin k} (hi : alpha1 k ≤ i.1) :
    nodeRepairBandwidth k r i = k + evenPartSize (alpha2 k) (r - 1) (i.1 - alpha1 k) := by
  have hnot : ¬ i.1 < alpha1 k := Nat.not_lt.mpr hi
  simp [nodeRepairBandwidth, hnot]

/-- Total repair bandwidth $\sum_{i < \alpha_1} \gamma_i$ of the first $\alpha_1$ systematic nodes
(Equation (1), `\eqref{eq1}`). -/
def firstHalfRepairBandwidth (k r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < alpha1 k), nodeRepairBandwidth k r i

/-- Total repair bandwidth $\sum_{i \ge \alpha_1} \gamma_i$ of the last $\alpha_2$ systematic nodes
(Equation (2), `\eqref{eq2}`). -/
def secondHalfRepairBandwidth (k r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ alpha1 k ≤ i.1), nodeRepairBandwidth k r i

/-- Total repair bandwidth $\sum_{i : \text{Fin } k} \gamma_i$ across all $k$ systematic nodes. -/
def totalRepairBandwidth (k r : ℕ) : ℕ :=
  ∑ i : Fin k, nodeRepairBandwidth k r i

/-- Average repair bandwidth $\gamma = \frac{1}{k} \sum_{i=0}^{k-1} \gamma_i$ of the $k$ systematic
nodes. -/
def avgRepairBandwidth (k r : ℕ) : ℚ :=
  (totalRepairBandwidth k r : ℚ) / (k : ℚ)

/-- Average repair bandwidth ratio $\rho = \gamma / (2k)$ of the $k$ systematic nodes
(Section II.C, Theorem 1). -/
def avgRepairBandwidthRatio (k r : ℕ) : ℚ :=
  avgRepairBandwidth k r / (2 * (k : ℚ))

theorem totalRepairBandwidth_eq_add_halves (k r : ℕ) :
    totalRepairBandwidth k r = firstHalfRepairBandwidth k r + secondHalfRepairBandwidth k r := by
  unfold totalRepairBandwidth firstHalfRepairBandwidth secondHalfRepairBandwidth
  have hcompl :
      (Finset.univ.filter fun i : Fin k ↦ alpha1 k ≤ i.1) =
        (Finset.univ.filter fun i : Fin k ↦ ¬ i.1 < alpha1 k) := by
    ext i
    simp
  rw [hcompl, Finset.sum_filter_add_sum_filter_not]

private lemma sum_range_add_evenPartSize (k α m : ℕ) (hm : 1 ≤ m) :
    (∑ x ∈ Finset.range α, (k + evenPartSize α m x)) =
      (k + α / m) * α + (α % m) * (α / m + 1) := by
  let A := (m - α % m) * (α / m)
  let B := (α % m) * (α / m + 1)
  have hsplit : A + B = α := evenPart_split_identity α m hm
  have hr : Finset.range α = Finset.range (A + B) := by rw [hsplit]
  have h1 : (∑ x ∈ Finset.range A, (k + evenPartSize α m x)) = A * (k + α / m) := by
    calc
      (∑ x ∈ Finset.range A, (k + evenPartSize α m x))
          = ∑ _x ∈ Finset.range A, (k + α / m) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hlt : x < A := Finset.mem_range.mp hx
            simp [evenPartSize_def, A, hlt]
      _ = A * (k + α / m) := by simp
  have h2 : (∑ x ∈ Finset.range B, (k + evenPartSize α m (A + x))) = B * (k + α / m + 1) := by
    calc
      (∑ x ∈ Finset.range B, (k + evenPartSize α m (A + x)))
          = ∑ _x ∈ Finset.range B, (k + α / m + 1) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hnot : ¬ A + x < A := by omega
            simp [evenPartSize_def, A, hnot, Nat.add_assoc]
      _ = B * (k + α / m + 1) := by simp
  rw [hr, Finset.sum_range_add, h1, h2]
  calc
    A * (k + α / m) + B * (k + α / m + 1)
        = (k + α / m) * (A + B) + B := by ring
    _ = (k + α / m) * α + (α % m) * (α / m + 1) := by rw [hsplit]

/-- **Equation (1)** (`\eqref{eq1}`): total repair bandwidth of the first $\alpha_1$ systematic
nodes. -/
theorem firstHalfRepairBandwidth_eq (k : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    firstHalfRepairBandwidth k r =
      (k + u1 k r) * alpha1 k + v1 k r * (u1 k r + 1) := by
  unfold firstHalfRepairBandwidth
  rw [u1_def, v1_def]
  have hα1 : alpha1 k ≤ k := alpha1_le k
  have hbij :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < alpha1 k), nodeRepairBandwidth k r i) =
        ∑ x ∈ Finset.range (alpha1 k), (k + evenPartSize (alpha1 k) (r - 1) x) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxlt : x < alpha1 k := Finset.mem_range.mp hx
      refine ⟨⟨x, Nat.lt_of_lt_of_le hxlt hα1⟩, ?_, rfl⟩
      simp [hxlt]
    · intro i hi
      exact nodeRepairBandwidth_of_lt (Finset.mem_filter.mp hi).2
  rw [hbij, sum_range_add_evenPartSize k (alpha1 k) (r - 1) (by omega)]

/-- **Equation (2)** (`\eqref{eq2}`): total repair bandwidth of the last $\alpha_2$ systematic
nodes. -/
theorem secondHalfRepairBandwidth_eq (k : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    secondHalfRepairBandwidth k r =
      (k + u2 k r) * alpha2 k + v2 k r * (u2 k r + 1) := by
  unfold secondHalfRepairBandwidth
  rw [u2_def, v2_def]
  have hsum := alpha1_add_alpha2 k
  have hbij :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ alpha1 k ≤ i.1), nodeRepairBandwidth k r i) =
        ∑ x ∈ Finset.range (alpha2 k), (k + evenPartSize (alpha2 k) (r - 1) x) := by
    refine Finset.sum_bij (fun i _ ↦ i.1 - alpha1 k) ?_ ?_ ?_ ?_
    · intro i hi
      have hge : alpha1 k ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hilt := i.2
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      have hge₁ : alpha1 k ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
      have hge₂ : alpha1 k ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro x hx
      have hxlt : x < alpha2 k := Finset.mem_range.mp hx
      refine ⟨⟨alpha1 k + x, by omega⟩, ?_, Nat.add_sub_cancel_left (alpha1 k) x⟩
      simp
    · intro i hi
      exact nodeRepairBandwidth_of_ge (Finset.mem_filter.mp hi).2
  rw [hbij, sum_range_add_evenPartSize k (alpha2 k) (r - 1) (by omega)]

/-- Closed-form sum of $\gamma_i$ across all $k$ systematic nodes, combining Equations (1) and
(2). -/
theorem totalRepairBandwidth_eq (k : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    totalRepairBandwidth k r =
      ((k + u1 k r) * alpha1 k + v1 k r * (u1 k r + 1)) +
        ((k + u2 k r) * alpha2 k + v2 k r * (u2 k r + 1)) := by
  rw [totalRepairBandwidth_eq_add_halves, firstHalfRepairBandwidth_eq k hr,
    secondHalfRepairBandwidth_eq k hr]

/-- **Theorem 1**: the average repair bandwidth ratio $\rho = \gamma / (2k)$ of the
$k$ systematic nodes equals
$$\frac{1}{2} + \frac{u_1 \alpha_1 + u_2 \alpha_2 + v_1 (u_1 + 1) + v_2 (u_2 + 1)}{2 k^2}.$$ -/
theorem avgRepairBandwidthRatio_eq {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) :
    avgRepairBandwidthRatio k r =
      1 / 2 +
        ((u1 k r : ℚ) * (alpha1 k : ℚ) + (u2 k r : ℚ) * (alpha2 k : ℚ) +
          (v1 k r : ℚ) * ((u1 k r : ℚ) + 1) + (v2 k r : ℚ) * ((u2 k r : ℚ) + 1)) /
          (2 * (k : ℚ) ^ 2) := by
  unfold avgRepairBandwidthRatio avgRepairBandwidth
  have htot :
      totalRepairBandwidth k r =
        k * k + (u1 k r * alpha1 k + u2 k r * alpha2 k +
          v1 k r * (u1 k r + 1) + v2 k r * (u2 k r + 1)) := by
    have hsum : alpha1 k + alpha2 k = k := alpha1_add_alpha2 k
    calc
      totalRepairBandwidth k r
          = ((k + u1 k r) * alpha1 k + v1 k r * (u1 k r + 1)) +
              ((k + u2 k r) * alpha2 k + v2 k r * (u2 k r + 1)) :=
            totalRepairBandwidth_eq k hr
      _ = k * (alpha1 k + alpha2 k) + (u1 k r * alpha1 k + u2 k r * alpha2 k +
            v1 k r * (u1 k r + 1) + v2 k r * (u2 k r + 1)) := by ring
      _ = k * k + (u1 k r * alpha1 k + u2 k r * alpha2 k +
            v1 k r * (u1 k r + 1) + v2 k r * (u2 k r + 1)) := by rw [hsum]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htot]
  push_cast
  field_simp [hk0]

/-! ### 2. Part cardinality under `evenPartIndex` and `canonicalBPDSchedule` -/

private lemma div_eq_iff_le_and_lt {x d q : ℕ} (hd : 0 < d) :
    x / d = q ↔ q * d ≤ x ∧ x < q * d + d := by
  constructor
  · rintro rfl
    refine ⟨Nat.div_mul_le_self x d, ?_⟩
    have h := Nat.lt_mul_div_succ x hd
    have hmul : d * (x / d + 1) = x / d * d + d := by ring
    omega
  · rintro ⟨hle, hlt⟩
    have h1 : q ≤ x / d := (Nat.le_div_iff_mul_le hd).mpr hle
    have hlt' : x < (q + 1) * d := by
      have : (q + 1) * d = q * d + d := by ring
      omega
    have h2 : x / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hlt'
    omega

/-- The fiber of `evenPartIndex α m` over `evenPartIndex α m x₀` inside `Finset.range α` has
cardinality `evenPartSize α m x₀`. -/
theorem card_filter_evenPartIndex_eq {α m x₀ : ℕ} (hm : 1 ≤ m) (hx₀ : x₀ < α) :
    ((Finset.range α).filter fun x ↦ evenPartIndex α m x = evenPartIndex α m x₀).card =
      evenPartSize α m x₀ := by
  have hsplit := evenPart_split_identity α m hm
  let u := α / m
  let v := α % m
  let A := (m - v) * u
  by_cases hlt₀ : x₀ < A
  · have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 ↦ by
      have hA0 : A = 0 := by simp [A, u, hu0]
      omega
    let p := x₀ / u
    have hp_lt : p < m - v := (Nat.div_lt_iff_lt_mul hu_pos).mpr hlt₀
    have hp_le : p * u + u ≤ A := by
      calc
        p * u + u = (p + 1) * u := by ring
        _ ≤ (m - v) * u := Nat.mul_le_mul_right u (by omega)
        _ = A := rfl
    have hset :
        ((Finset.range α).filter fun x ↦ evenPartIndex α m x = evenPartIndex α m x₀) =
          Finset.Ico (p * u) (p * u + u) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      simp only [evenPartIndex_def]
      change (x < α ∧
        (if x < A then x / u else m - v + (x - A) / (u + 1)) =
          if x₀ < A then x₀ / u else m - v + (x₀ - A) / (u + 1)) ↔
        p * u ≤ x ∧ x < p * u + u
      simp only [hlt₀, ↓reduceIte]
      change (x < α ∧ (if x < A then x / u else m - v + (x - A) / (u + 1)) = p) ↔
        p * u ≤ x ∧ x < p * u + u
      constructor
      · rintro ⟨-, hidx⟩
        split_ifs at hidx with hlt
        · exact (div_eq_iff_le_and_lt hu_pos).mp hidx
        · exfalso
          exact not_le_of_gt hp_lt (hidx ▸ Nat.le_add_right (m - v) ((x - A) / (u + 1)))
      · rintro ⟨hle, hlt⟩
        have hxA : x < A := Nat.lt_of_lt_of_le hlt hp_le
        have hxα : x < α := Nat.lt_of_lt_of_le hxA ((Nat.le_add_right A _).trans_eq hsplit)
        refine ⟨hxα, ?_⟩
        simp only [hxA, ↓reduceIte]
        exact (div_eq_iff_le_and_lt hu_pos).mpr ⟨hle, hlt⟩
    rw [hset, Nat.card_Ico, Nat.add_sub_cancel_left, evenPartSize_def]
    change u = if x₀ < A then u else u + 1
    simp only [hlt₀, ↓reduceIte]
  · have hge₀ : A ≤ x₀ := Nat.le_of_not_lt hlt₀
    let q := (x₀ - A) / (u + 1)
    have hrem₀ : x₀ - A < v * (u + 1) := Nat.sub_lt_left_of_lt_add hge₀ (hsplit.symm ▸ hx₀)
    have hq_lt : q < v :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos u)).mpr hrem₀
    have hq_le : A + q * (u + 1) + (u + 1) ≤ α := by
      calc
        A + q * (u + 1) + (u + 1) = A + (q + 1) * (u + 1) := by ring
        _ ≤ A + v * (u + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (u + 1) (by omega)) A
        _ = α := hsplit
    have hset :
        ((Finset.range α).filter fun x ↦ evenPartIndex α m x = evenPartIndex α m x₀) =
          Finset.Ico (A + q * (u + 1)) (A + q * (u + 1) + (u + 1)) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      simp only [evenPartIndex_def]
      change (x < α ∧
        (if x < A then x / u else m - v + (x - A) / (u + 1)) =
          if x₀ < A then x₀ / u else m - v + (x₀ - A) / (u + 1)) ↔
        A + q * (u + 1) ≤ x ∧ x < A + q * (u + 1) + (u + 1)
      simp only [hlt₀, ↓reduceIte]
      change (x < α ∧ (if x < A then x / u else m - v + (x - A) / (u + 1)) = m - v + q) ↔
        A + q * (u + 1) ≤ x ∧ x < A + q * (u + 1) + (u + 1)
      constructor
      · rintro ⟨-, hidx⟩
        split_ifs at hidx with hlt
        · exfalso
          have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 ↦ by
            have hA0 : A = 0 := by simp [A, u, hu0]
            omega
          have hdiv_lt : x / u < m - v := (Nat.div_lt_iff_lt_mul hu_pos).mpr hlt
          exact not_le_of_gt hdiv_lt (hidx ▸ Nat.le_add_right (m - v) q)
        · have hq_eq : (x - A) / (u + 1) = q := Nat.add_left_cancel hidx
          have hge : A ≤ x := Nat.le_of_not_lt hlt
          obtain ⟨hb₁, hb₂⟩ := (div_eq_iff_le_and_lt (Nat.succ_pos u)).mp hq_eq
          refine ⟨?_, ?_⟩
          · calc
              A + q * (u + 1) ≤ A + (x - A) := Nat.add_le_add_left hb₁ A
              _ = x := Nat.add_sub_of_le hge
          · calc
              x = A + (x - A) := (Nat.add_sub_of_le hge).symm
              _ < A + (q * (u + 1) + (u + 1)) := Nat.add_lt_add_left hb₂ A
              _ = A + q * (u + 1) + (u + 1) := (Nat.add_assoc _ _ _).symm
      · rintro ⟨hle, hlt⟩
        have hge : A ≤ x := (Nat.le_add_right A (q * (u + 1))).trans hle
        have hnotA : ¬ x < A := not_lt_of_ge hge
        have hxα : x < α := Nat.lt_of_lt_of_le hlt hq_le
        refine ⟨hxα, ?_⟩
        simp only [hnotA, ↓reduceIte]
        have hq_eq : (x - A) / (u + 1) = q :=
          (div_eq_iff_le_and_lt (Nat.succ_pos u)).mpr
            ⟨Nat.le_sub_of_add_le' hle,
              Nat.sub_lt_left_of_lt_add hge (by rwa [← Nat.add_assoc])⟩
        rw [hq_eq]
    rw [hset, Nat.card_Ico, Nat.add_sub_cancel_left, evenPartSize_def]
    change u + 1 = if x₀ < A then u else u + 1
    simp only [hlt₀, ↓reduceIte]

/-- For a systematic node $i_0$ in the first half ($i_0 < \alpha_1$) and $2 \le r$, its assigned
parity column under `canonicalBPDSchedule k r` is
$j_p = \text{evenPartIndex } \alpha_1 \, (r - 1) \, i_0 + 1 \in \{1, \dots, r - 1\}$. -/
def canonicalUpperParityCol {k r : ℕ} (hr : 2 ≤ r) (i₀ : Fin k)
    (hi₀ : i₀.1 < alpha1 k) : Fin r :=
  ⟨evenPartIndex (alpha1 k) (r - 1) i₀.1 + 1, by
    have hlt := evenPartIndex_lt (α := alpha1 k) (m := r - 1) (x := i₀.1) (by omega) hi₀
    omega⟩

/-- For a systematic node $i_0$ in the second half ($\alpha_1 \le i_0$) and $2 \le r$, its assigned
parity column under `canonicalBPDSchedule k r` is
$j_p = \text{evenPartIndex } \alpha_2 \, (r - 1) \, (i_0 - \alpha_1) + 1 \in \{1, \dots, r - 1\}$.
-/
def canonicalLowerParityCol {k r : ℕ} (hr : 2 ≤ r) (i₀ : Fin k)
    (hi₀ : alpha1 k ≤ i₀.1) : Fin r :=
  ⟨evenPartIndex (alpha2 k) (r - 1) (i₀.1 - alpha1 k) + 1, by
    have hsum := alpha1_add_alpha2 k
    have hi_lt := i₀.2
    have hlt := evenPartIndex_lt (α := alpha2 k) (m := r - 1) (x := i₀.1 - alpha1 k)
      (by omega) (by omega)
    omega⟩

@[simp]
theorem canonicalBPDSchedule_upperPiggyback_canonicalUpperParityCol {k r : ℕ} (hr : 2 ≤ r)
    (i₀ : Fin k) (hi₀ : i₀.1 < alpha1 k) :
    (canonicalBPDSchedule k r).upperPiggyback i₀
      (canonicalUpperParityCol hr i₀ hi₀) = true := by
  rw [canonicalBPDSchedule_upperPiggyback_iff]
  simp [canonicalUpperParityCol, hi₀]

@[simp]
theorem canonicalBPDSchedule_lowerPiggyback_canonicalLowerParityCol {k r : ℕ} (hr : 2 ≤ r)
    (i₀ : Fin k) (hi₀ : alpha1 k ≤ i₀.1) :
    (canonicalBPDSchedule k r).lowerPiggyback i₀
      (canonicalLowerParityCol hr i₀ hi₀) = true := by
  rw [canonicalBPDSchedule_lowerPiggyback_iff]
  simp [canonicalLowerParityCol, hi₀]

theorem card_filter_upperPiggyback_canonicalUpperParityCol {k r : ℕ} (hr : 2 ≤ r)
    (i₀ : Fin k) (hi₀ : i₀.1 < alpha1 k) :
    (Finset.univ.filter fun i : Fin k ↦
      (canonicalBPDSchedule k r).upperPiggyback i
        (canonicalUpperParityCol hr i₀ hi₀) = true).card =
        evenPartSize (alpha1 k) (r - 1) i₀.1 := by
  rw [← card_filter_evenPartIndex_eq (α := alpha1 k) (m := r - 1) (by omega) hi₀]
  have hα1 : alpha1 k ≤ k := alpha1_le k
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rcases (canonicalBPDSchedule_upperPiggyback_iff i _).mp hi.2 with ⟨hilt, -, heq⟩
    dsimp only [canonicalUpperParityCol] at heq
    exact ⟨Finset.mem_range.mpr hilt, by omega⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨⟨x, Nat.lt_of_lt_of_le hx.1 hα1⟩, ?_, rfl⟩
    rw [Finset.mem_filter, canonicalBPDSchedule_upperPiggyback_iff]
    dsimp only [canonicalUpperParityCol]
    exact ⟨Finset.mem_univ _, hx.1, by omega, by omega⟩

theorem card_filter_lowerPiggyback_canonicalLowerParityCol {k r : ℕ} (hr : 2 ≤ r)
    (i₀ : Fin k) (hi₀ : alpha1 k ≤ i₀.1) :
    (Finset.univ.filter fun i : Fin k ↦
      (canonicalBPDSchedule k r).lowerPiggyback i
        (canonicalLowerParityCol hr i₀ hi₀) = true).card =
        evenPartSize (alpha2 k) (r - 1) (i₀.1 - alpha1 k) := by
  have hsum := alpha1_add_alpha2 k
  have hi₀_sub : i₀.1 - alpha1 k < alpha2 k := by
    have := i₀.2
    omega
  rw [← card_filter_evenPartIndex_eq (α := alpha2 k) (m := r - 1) (by omega) hi₀_sub]
  refine Finset.card_bij (fun i _ ↦ i.1 - alpha1 k) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rcases (canonicalBPDSchedule_lowerPiggyback_iff i _).mp hi.2 with ⟨hige, -, heq⟩
    dsimp only [canonicalLowerParityCol] at heq
    have := i.2
    exact ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro i₁ hi₁ i₂ hi₂ h
    rcases (canonicalBPDSchedule_lowerPiggyback_iff i₁ _).mp (Finset.mem_filter.mp hi₁).2 with
      ⟨hge₁, -, -⟩
    rcases (canonicalBPDSchedule_lowerPiggyback_iff i₂ _).mp (Finset.mem_filter.mp hi₂).2 with
      ⟨hge₂, -, -⟩
    exact Fin.ext (by omega)
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨⟨alpha1 k + x, by omega⟩, ?_, Nat.add_sub_cancel_left (alpha1 k) x⟩
    rw [Finset.mem_filter, canonicalBPDSchedule_lowerPiggyback_iff]
    dsimp only [canonicalLowerParityCol]
    refine ⟨Finset.mem_univ _, Nat.le_add_right _ _, by omega, ?_⟩
    have hsub : alpha1 k + x - alpha1 k = x := Nat.add_sub_cancel_left (alpha1 k) x
    rw [hsub, hx.2]

/-! ### 3. Linear exact repair of systematic nodes (`TauCeti.HasLinearRepair`) -/

section LinearRepair

variable {F : Type*} [Field F] {k r : ℕ}

/-- Download profile $\beta : \{\text{Fin.castAdd } r \, i_0\}^c \to \mathbb{N}$ for repairing a
first-half systematic node $i_0$ whose upper piggyback lies in parity column $j_p$:
* $2$ symbols from each helper systematic node $i \ne i_0$ with `S.upperPiggyback i j_p = true`,
* $1$ symbol from each remaining helper systematic node $i \ne i_0$,
* $1$ symbol each from parity node $0$ and parity node $j_p$, and $0$ from all other parity
  nodes. -/
def upperRepairProfile (S : BPDSchedule k r) (j_p : Fin r) (i₀ : Fin k)
    (x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r)))) : ℕ :=
  if h : x.1.1 < k then
    if S.upperPiggyback ⟨x.1.1, h⟩ j_p then 2 else 1
  else
    if x.1.1 - k = 0 ∨ x.1.1 - k = j_p.1 then 1 else 0

/-- Download profile $\beta : \{\text{Fin.castAdd } r \, i_0\}^c \to \mathbb{N}$ for repairing a
second-half systematic node $i_0$ whose lower piggyback lies in parity column $j_p$:
* $2$ symbols from each helper systematic node $i \ne i_0$ with `S.lowerPiggyback i j_p = true`,
* $1$ symbol from each remaining helper systematic node $i \ne i_0$,
* $1$ symbol each from parity node $0$ and parity node $j_p$, and $0$ from all other parity
  nodes. -/
def lowerRepairProfile (S : BPDSchedule k r) (j_p : Fin r) (i₀ : Fin k)
    (x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r)))) : ℕ :=
  if h : x.1.1 < k then
    if S.lowerPiggyback ⟨x.1.1, h⟩ j_p then 2 else 1
  else
    if x.1.1 - k = 0 ∨ x.1.1 - k = j_p.1 then 1 else 0

private lemma sum_compl_singleton_eq_add {i₀ : Fin k}
    (f : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) → ℕ)
    (fsys : Fin k → ℕ) (fpar : Fin r → ℕ)
    (hsys : ∀ (i : Fin k) (hi : Fin.castAdd r i ∈ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r)))),
      f ⟨Fin.castAdd r i, hi⟩ = fsys i)
    (hpar : ∀ (j : Fin r) (hj : Fin.natAdd k j ∈ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r)))),
      f ⟨Fin.natAdd k j, hj⟩ = fpar j) :
    (∑ x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))), f x) =
      (∑ i ∈ Finset.univ.erase i₀, fsys i) + ∑ j : Fin r, fpar j := by
  classical
  let g : Fin (k + r) → ℕ := fun x ↦
    if hx : x ∈ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) then f ⟨x, hx⟩ else 0
  have h1 :
      (∑ x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))), f x) =
        ∑ x : Fin (k + r), g x := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))).toFinset))]
    · refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Set.mem_toFinset.mpr x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩) fun x _ ↦ ?_
      have hx2 := x.2
      dsimp only [g]
      split_ifs
      rfl
    · intro x _ hx
      have hnot : x ∉ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) := by
        simpa using hx
      dsimp only [g]
      split_ifs
      rfl
  rw [h1, Fin.sum_univ_add]
  congr 1
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase i₀))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hmem : Fin.castAdd r i ∈ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) := by
        simp [(Fin.castAdd_injective k r).ne hne]
      dsimp only [g]
      split_ifs
      exact hsys i hmem
    · intro i _ hi
      have heq : i = i₀ := by simpa using hi
      subst heq
      have hnot : Fin.castAdd r i ∉ ({Fin.castAdd r i}ᶜ : Set (Fin (k + r))) := by simp
      dsimp only [g]
      split_ifs
      rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem : Fin.natAdd k j ∈ ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) := by
      change Fin.natAdd k j ≠ Fin.castAdd r i₀
      intro h
      have hv := congrArg Fin.val h
      change k + j.1 = i₀.1 at hv
      have := i₀.2
      omega
    dsimp only [g]
    split_ifs
    exact hpar j hmem

private lemma sum_repairProfile_aux (ind : Fin k → Bool) {j_p : Fin r} {i₀ : Fin k}
    (hr : 1 ≤ r) (hind₀ : ind i₀ = true) (hjp0 : j_p.1 ≠ 0) :
    (∑ i ∈ Finset.univ.erase i₀, (if ind i then 2 else 1)) +
      (∑ j : Fin r, (if j.1 = 0 ∨ j.1 = j_p.1 then 1 else 0)) =
        k + (Finset.univ.filter fun i : Fin k ↦ ind i = true).card := by
  have hpar : (∑ j : Fin r, (if j.1 = 0 ∨ j.1 = j_p.1 then 1 else 0)) = 2 := by
    let j₀ : Fin r := ⟨0, by omega⟩
    have hne : j₀ ≠ j_p := fun h ↦ hjp0 (congrArg Fin.val h).symm
    have hfilter :
        (Finset.univ.filter fun j : Fin r ↦ j.1 = 0 ∨ j.1 = j_p.1) = {j₀, j_p} := by
      ext j
      simp [j₀, Fin.ext_iff]
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair hne]
  have hsys :
      (∑ i ∈ Finset.univ.erase i₀, (if ind i then 2 else 1)) + 2 =
        ∑ i : Fin k, (1 + if ind i = true then 1 else 0) := by
    have hsum :=
      (Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ if ind i then 2 else 1)
        (Finset.mem_univ i₀)).symm
    have hi₀ : (if ind i₀ then 2 else 1) = 2 := by simp [hind₀]
    rw [hi₀, add_comm] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ind i <;> rfl
  rw [hpar, hsys, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

theorem sum_upperRepairProfile_eq (S : BPDSchedule k r) {j_p : Fin r} {i₀ : Fin k}
    (hu₀ : S.upperPiggyback i₀ j_p = true) :
    (∑ x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))), upperRepairProfile S j_p i₀ x) =
      k + (Finset.univ.filter fun i : Fin k ↦ S.upperPiggyback i j_p = true).card := by
  have hjp0 : j_p.1 ≠ 0 := S.upper_col_ne_zero i₀ j_p hu₀
  have hr : 1 ≤ r := by
    have := j_p.2
    omega
  rw [sum_compl_singleton_eq_add (upperRepairProfile S j_p i₀)
    (fun i ↦ if S.upperPiggyback i j_p then 2 else 1)
    (fun j ↦ if j.1 = 0 ∨ j.1 = j_p.1 then 1 else 0)]
  · exact sum_repairProfile_aux (fun i ↦ S.upperPiggyback i j_p) hr hu₀ hjp0
  · intro i hi
    simp [upperRepairProfile, i.2]
  · intro j hj
    simp [upperRepairProfile]

theorem sum_lowerRepairProfile_eq (S : BPDSchedule k r) {j_p : Fin r} {i₀ : Fin k}
    (hl₀ : S.lowerPiggyback i₀ j_p = true) :
    (∑ x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))), lowerRepairProfile S j_p i₀ x) =
      k + (Finset.univ.filter fun i : Fin k ↦ S.lowerPiggyback i j_p = true).card := by
  have hjp0 : j_p.1 ≠ 0 := S.lower_col_ne_zero i₀ j_p hl₀
  have hr : 1 ≤ r := by
    have := j_p.2
    omega
  rw [sum_compl_singleton_eq_add (lowerRepairProfile S j_p i₀)
    (fun i ↦ if S.lowerPiggyback i j_p then 2 else 1)
    (fun j ↦ if j.1 = 0 ∨ j.1 = j_p.1 then 1 else 0)]
  · exact sum_repairProfile_aux (fun i ↦ S.lowerPiggyback i j_p) hr hl₀ hjp0
  · intro i hi
    simp [lowerRepairProfile, i.2]
  · intro j hj
    simp [lowerRepairProfile]

private def sysHelperNode {i₀ : Fin k} (i : Fin k) (hi : i ≠ i₀) :
    ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) :=
  ⟨Fin.castAdd r i, by simp [(Fin.castAdd_injective k r).ne hi]⟩

private def parHelperNode (i₀ : Fin k) (j : Fin r) :
    ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) :=
  ⟨Fin.natAdd k j, by
    change Fin.natAdd k j ≠ Fin.castAdd r i₀
    intro h
    have hv := congrArg Fin.val h
    change k + j.1 = i₀.1 at hv
    have := i₀.2
    omega⟩

private lemma upperRepairProfile_sysHelperNode_pos (S : BPDSchedule k r) (j_p : Fin r)
    {i₀ i : Fin k} (hi : i ≠ i₀) :
    0 < upperRepairProfile S j_p i₀ (sysHelperNode i hi) := by
  dsimp only [upperRepairProfile, sysHelperNode]
  have hval : (Fin.castAdd r i).1 = i.1 := rfl
  have hilt := i.2
  split_ifs <;> omega

private lemma upperRepairProfile_sysHelperNode_gt_one (S : BPDSchedule k r) (j_p : Fin r)
    {i₀ i : Fin k} (hi : i ≠ i₀) (hu : S.upperPiggyback i j_p = true) :
    1 < upperRepairProfile S j_p i₀ (sysHelperNode i hi) := by
  dsimp only [upperRepairProfile, sysHelperNode]
  have hval : (Fin.castAdd r i).1 = i.1 := rfl
  have hilt := i.2
  split_ifs with h1 h2
  · omega
  · exfalso
    exact h2 hu
  · omega
  · omega

private lemma upperRepairProfile_parHelperNode_zero_pos (S : BPDSchedule k r) (j_p : Fin r)
    (i₀ : Fin k) {j₀ : Fin r} (hj₀ : j₀.1 = 0) :
    0 < upperRepairProfile S j_p i₀ (parHelperNode i₀ j₀) := by
  dsimp only [upperRepairProfile, parHelperNode]
  have hval : (Fin.natAdd k j₀).1 = k + j₀.1 := rfl
  split_ifs <;> omega

private lemma upperRepairProfile_parHelperNode_jp_pos (S : BPDSchedule k r) (j_p : Fin r)
    (i₀ : Fin k) :
    0 < upperRepairProfile S j_p i₀ (parHelperNode i₀ j_p) := by
  dsimp only [upperRepairProfile, parHelperNode]
  have hval : (Fin.natAdd k j_p).1 = k + j_p.1 := rfl
  split_ifs <;> omega

/-- Any first-half systematic node $i_0$ piggybacked into parity column $j_p$ (`S.upperPiggyback i₀
j_p = true`) admits a linear exact repair procedure (`TauCeti.HasLinearRepair`) from all remaining
$n - 1$ nodes with download profile `upperRepairProfile S j_p i₀`. -/
theorem hasLinearRepair_of_upperPiggyback
    {P : Matrix (Fin k) (Fin r) F} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) (lam : F) {i₀ : Fin k} {j_p : Fin r}
    (hu₀ : S.upperPiggyback i₀ j_p = true) :
    TauCeti.HasLinearRepair (bpdArrayCode P S lam) (Fin.castAdd r i₀)
      ({Fin.castAdd r i₀}ᶜ) (upperRepairProfile S j_p i₀) := by
  classical
  have hjp0 : j_p.1 ≠ 0 := S.upper_col_ne_zero i₀ j_p hu₀
  let j₀ : Fin r := ⟨0, by have := j_p.2; omega⟩
  let D : Set (Fin (k + r)) := {Fin.castAdd r i₀}ᶜ
  let β : D → ℕ := upperRepairProfile S j_p i₀
  refine ⟨by simp, ?_⟩
  let helper : ∀ x : D, (Fin 2 → F) →ₗ[F] (Fin (β x) → F) := fun x ↦
    { toFun := fun v t ↦ if t.1 = 0 then v 1 else v 0
      map_add' := fun v₁ v₂ ↦ by
        ext t
        by_cases ht : t.1 = 0 <;> simp [ht]
      map_smul' := fun c v ↦ by
        ext t
        by_cases ht : t.1 = 0 <;> simp [ht] }
  let E := Finset.univ.erase i₀
  let U := E.filter fun i : Fin k ↦ S.upperPiggyback i j_p = true
  let recB : (∀ x : D, Fin (β x) → F) → F := fun y ↦
    (P i₀ j₀)⁻¹ *
      (y (parHelperNode i₀ j₀) ⟨0, upperRepairProfile_parHelperNode_zero_pos S j_p i₀ rfl⟩ -
        ∑ i ∈ E.attach,
          y (sysHelperNode i.1 (Finset.ne_of_mem_erase i.2))
            ⟨0, upperRepairProfile_sysHelperNode_pos S j_p (Finset.ne_of_mem_erase i.2)⟩ *
              P i.1 j₀)
  let recA : (∀ x : D, Fin (β x) → F) → F := fun y ↦
    y (parHelperNode i₀ j_p) ⟨0, upperRepairProfile_parHelperNode_jp_pos S j_p i₀⟩ -
      (recB y * P i₀ j_p +
        ∑ i ∈ E.attach,
          y (sysHelperNode i.1 (Finset.ne_of_mem_erase i.2))
            ⟨0, upperRepairProfile_sysHelperNode_pos S j_p (Finset.ne_of_mem_erase i.2)⟩ *
              P i.1 j_p) -
      ∑ i ∈ U.attach,
        y (sysHelperNode i.1 (Finset.ne_of_mem_erase (Finset.mem_filter.mp i.2).1))
          ⟨1, upperRepairProfile_sysHelperNode_gt_one S j_p
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp i.2).1)
            (Finset.mem_filter.mp i.2).2⟩
  have hrecB_add : ∀ y₁ y₂, recB (y₁ + y₂) = recB y₁ + recB y₂ := fun y₁ y₂ ↦ by
    dsimp only [recB]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have hrecB_smul : ∀ (c : F) y, recB (c • y) = c * recB y := fun c y ↦ by
    dsimp only [recB]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  let recover : (∀ x : D, Fin (β x) → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun y s ↦ if s = 0 then recA y else recB y
      map_add' := fun y₁ y₂ ↦ by
        ext s
        by_cases hs : s = 0
        · simp only [hs, ↓reduceIte, Pi.add_apply]
          dsimp only [recA]
          rw [hrecB_add]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        · simp [hs, hrecB_add]
      map_smul' := fun c y ↦ by
        ext s
        by_cases hs : s = 0
        · simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          dsimp only [recA]
          rw [hrecB_smul]
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          ring
        · simp [hs, hrecB_smul] }
  refine ⟨helper, recover, ?_⟩
  rintro c ⟨m, rfl⟩
  let y₀ : ∀ x : D, Fin (β x) → F := fun x ↦ helper x (bpdEncodeLinearMap P S lam m x.1)
  have hP0_ne : P i₀ j₀ ≠ 0 := hP.entry_ne_zero i₀ j₀
  have hp0_eq :
      bpdEncodeLinearMap P S lam m (Fin.natAdd k j₀) 1 =
        m i₀ 1 * P i₀ j₀ +
          ∑ i ∈ E.attach, m i.1 1 * P i.1 j₀ := by
    rw [bpdEncodeLinearMap_parity_one]
    have hno_piggy :
        (∑ i : Fin k, m i 0 * (if S.upperPiggyback i j₀ then (1 : F) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfalse : S.upperPiggyback i j₀ = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        exact S.upper_col_ne_zero i j₀ htrue rfl
      simp [hfalse]
    rw [hno_piggy, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.sum_attach E (fun i ↦ m i 1 * P i j₀)]
  have hrecB_eq : recB y₀ = m i₀ 1 := by
    dsimp only [recB, y₀, helper, parHelperNode, sysHelperNode]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, bpdEncodeLinearMap_apply_systematic,
      hp0_eq, add_sub_cancel_right]
    rw [mul_comm (m i₀ 1) (P i₀ j₀), inv_mul_cancel_left₀ hP0_ne]
  have hrecA_eq : recA y₀ = m i₀ 0 := by
    dsimp only [recA]
    rw [hrecB_eq]
    dsimp only [y₀, helper, parHelperNode, sysHelperNode]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_ne_zero,
      bpdEncodeLinearMap_apply_systematic]
    rw [bpdEncodeLinearMap_parity_one,
      ← Finset.add_sum_erase _ (fun i ↦ m i 1 * P i j_p) (Finset.mem_univ i₀),
      ← Finset.sum_attach E (fun i ↦ m i 1 * P i j_p),
      ← Finset.add_sum_erase _ (fun i ↦ m i 0 * if S.upperPiggyback i j_p then (1 : F) else 0)
        (Finset.mem_univ i₀)]
    have hi₀_term :
        m i₀ 0 * (if S.upperPiggyback i₀ j_p then (1 : F) else 0) = m i₀ 0 := by
      simp [hu₀]
    have hU_sum :
        (∑ i ∈ E, m i 0 * (if S.upperPiggyback i j_p then (1 : F) else 0)) =
          ∑ i ∈ U.attach, m i.1 0 := by
      rw [Finset.sum_attach U (fun i ↦ m i 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : S.upperPiggyback i j_p = true <;> simp [h]
    rw [hi₀_term, hU_sum]
    ring
  ext s
  fin_cases s
  · simpa [recover, y₀] using hrecA_eq
  · simpa [recover, y₀] using hrecB_eq

private lemma lowerRepairProfile_sysHelperNode_pos (S : BPDSchedule k r) (j_p : Fin r)
    {i₀ i : Fin k} (hi : i ≠ i₀) :
    0 < lowerRepairProfile S j_p i₀ (sysHelperNode i hi) := by
  dsimp only [lowerRepairProfile, sysHelperNode]
  have hval : (Fin.castAdd r i).1 = i.1 := rfl
  have hilt := i.2
  split_ifs <;> omega

private lemma lowerRepairProfile_sysHelperNode_gt_one (S : BPDSchedule k r) (j_p : Fin r)
    {i₀ i : Fin k} (hi : i ≠ i₀) (hl : S.lowerPiggyback i j_p = true) :
    1 < lowerRepairProfile S j_p i₀ (sysHelperNode i hi) := by
  dsimp only [lowerRepairProfile, sysHelperNode]
  have hval : (Fin.castAdd r i).1 = i.1 := rfl
  have hilt := i.2
  split_ifs with h1 h2
  · omega
  · exfalso
    exact h2 hl
  · omega
  · omega

private lemma lowerRepairProfile_parHelperNode_zero_pos (S : BPDSchedule k r) (j_p : Fin r)
    (i₀ : Fin k) {j₀ : Fin r} (hj₀ : j₀.1 = 0) :
    0 < lowerRepairProfile S j_p i₀ (parHelperNode i₀ j₀) := by
  dsimp only [lowerRepairProfile, parHelperNode]
  have hval : (Fin.natAdd k j₀).1 = k + j₀.1 := rfl
  split_ifs <;> omega

private lemma lowerRepairProfile_parHelperNode_jp_pos (S : BPDSchedule k r) (j_p : Fin r)
    (i₀ : Fin k) :
    0 < lowerRepairProfile S j_p i₀ (parHelperNode i₀ j_p) := by
  dsimp only [lowerRepairProfile, parHelperNode]
  have hval : (Fin.natAdd k j_p).1 = k + j_p.1 := rfl
  split_ifs <;> omega

/-- Any second-half systematic node $i_0$ piggybacked into parity column $j_p$ (`S.lowerPiggyback i₀
j_p = true`) with $\lambda \ne 0$ admits a linear exact repair procedure (`TauCeti.HasLinearRepair`)
from all remaining $n - 1$ nodes with download profile `lowerRepairProfile S j_p i₀`. -/
theorem hasLinearRepair_of_lowerPiggyback
    {P : Matrix (Fin k) (Fin r) F} (hP : P.IsTotallyNonsingular)
    (S : BPDSchedule k r) {lam : F} (hlam : lam ≠ 0) {i₀ : Fin k} {j_p : Fin r}
    (hl₀ : S.lowerPiggyback i₀ j_p = true) :
    TauCeti.HasLinearRepair (bpdArrayCode P S lam) (Fin.castAdd r i₀)
      ({Fin.castAdd r i₀}ᶜ) (lowerRepairProfile S j_p i₀) := by
  classical
  have hjp0 : j_p.1 ≠ 0 := S.lower_col_ne_zero i₀ j_p hl₀
  let j₀ : Fin r := ⟨0, by have := j_p.2; omega⟩
  let D : Set (Fin (k + r)) := {Fin.castAdd r i₀}ᶜ
  let β : D → ℕ := lowerRepairProfile S j_p i₀
  refine ⟨by simp, ?_⟩
  let helper : ∀ x : D, (Fin 2 → F) →ₗ[F] (Fin (β x) → F) := fun x ↦
    { toFun := fun v t ↦ if t.1 = 0 then v 0 else v 1
      map_add' := fun v₁ v₂ ↦ by
        ext t
        by_cases ht : t.1 = 0 <;> simp [ht]
      map_smul' := fun c v ↦ by
        ext t
        by_cases ht : t.1 = 0 <;> simp [ht] }
  let E := Finset.univ.erase i₀
  let L := E.filter fun i : Fin k ↦ S.lowerPiggyback i j_p = true
  let recA : (∀ x : D, Fin (β x) → F) → F := fun y ↦
    (P i₀ j₀)⁻¹ *
      (y (parHelperNode i₀ j₀) ⟨0, lowerRepairProfile_parHelperNode_zero_pos S j_p i₀ rfl⟩ -
        ∑ i ∈ E.attach,
          y (sysHelperNode i.1 (Finset.ne_of_mem_erase i.2))
            ⟨0, lowerRepairProfile_sysHelperNode_pos S j_p (Finset.ne_of_mem_erase i.2)⟩ *
              P i.1 j₀)
  let recB : (∀ x : D, Fin (β x) → F) → F := fun y ↦
    lam⁻¹ *
      (y (parHelperNode i₀ j_p) ⟨0, lowerRepairProfile_parHelperNode_jp_pos S j_p i₀⟩ -
        (recA y * P i₀ j_p +
          ∑ i ∈ E.attach,
            y (sysHelperNode i.1 (Finset.ne_of_mem_erase i.2))
              ⟨0, lowerRepairProfile_sysHelperNode_pos S j_p (Finset.ne_of_mem_erase i.2)⟩ *
                P i.1 j_p)) -
      ∑ i ∈ L.attach,
        y (sysHelperNode i.1 (Finset.ne_of_mem_erase (Finset.mem_filter.mp i.2).1))
          ⟨1, lowerRepairProfile_sysHelperNode_gt_one S j_p
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp i.2).1)
            (Finset.mem_filter.mp i.2).2⟩
  have hrecA_add : ∀ y₁ y₂, recA (y₁ + y₂) = recA y₁ + recA y₂ := fun y₁ y₂ ↦ by
    dsimp only [recA]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have hrecA_smul : ∀ (c : F) y, recA (c • y) = c * recA y := fun c y ↦ by
    dsimp only [recA]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  let recover : (∀ x : D, Fin (β x) → F) →ₗ[F] (Fin 2 → F) :=
    { toFun := fun y s ↦ if s = 0 then recA y else recB y
      map_add' := fun y₁ y₂ ↦ by
        ext s
        by_cases hs : s = 0
        · simp [hs, hrecA_add]
        · simp only [hs, ↓reduceIte, Pi.add_apply]
          dsimp only [recB]
          rw [hrecA_add]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
      map_smul' := fun c y ↦ by
        ext s
        by_cases hs : s = 0
        · simp [hs, hrecA_smul]
        · simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          dsimp only [recB]
          rw [hrecA_smul]
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          ring }
  refine ⟨helper, recover, ?_⟩
  rintro c ⟨m, rfl⟩
  let y₀ : ∀ x : D, Fin (β x) → F := fun x ↦ helper x (bpdEncodeLinearMap P S lam m x.1)
  have hP0_ne : P i₀ j₀ ≠ 0 := hP.entry_ne_zero i₀ j₀
  have hp0_eq :
      bpdEncodeLinearMap P S lam m (Fin.natAdd k j₀) 0 =
        m i₀ 0 * P i₀ j₀ +
          ∑ i ∈ E.attach, m i.1 0 * P i.1 j₀ := by
    rw [bpdEncodeLinearMap_parity_zero]
    have hno_piggy :
        (∑ i : Fin k, m i 1 * (if S.lowerPiggyback i j₀ then lam else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfalse : S.lowerPiggyback i j₀ = false := by
        by_contra htrue
        simp only [Bool.not_eq_false] at htrue
        exact S.lower_col_ne_zero i j₀ htrue rfl
      simp [hfalse]
    rw [hno_piggy, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.sum_attach E (fun i ↦ m i 0 * P i j₀)]
  have hrecA_eq : recA y₀ = m i₀ 0 := by
    dsimp only [recA, y₀, helper, parHelperNode, sysHelperNode]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, bpdEncodeLinearMap_apply_systematic,
      hp0_eq, add_sub_cancel_right]
    rw [mul_comm (m i₀ 0) (P i₀ j₀), inv_mul_cancel_left₀ hP0_ne]
  have hrecB_eq : recB y₀ = m i₀ 1 := by
    dsimp only [recB]
    rw [hrecA_eq]
    dsimp only [y₀, helper, parHelperNode, sysHelperNode]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_ne_zero,
      bpdEncodeLinearMap_apply_systematic]
    rw [bpdEncodeLinearMap_parity_zero,
      ← Finset.add_sum_erase _ (fun i ↦ m i 0 * P i j_p) (Finset.mem_univ i₀),
      ← Finset.sum_attach E (fun i ↦ m i 0 * P i j_p),
      ← Finset.add_sum_erase _ (fun i ↦ m i 1 * if S.lowerPiggyback i j_p then lam else 0)
        (Finset.mem_univ i₀)]
    have hi₀_term :
        m i₀ 1 * (if S.lowerPiggyback i₀ j_p then lam else 0) = m i₀ 1 * lam := by
      simp [hl₀]
    have hL_sum :
        (∑ i ∈ E, m i 1 * (if S.lowerPiggyback i j_p then lam else 0)) =
          (∑ i ∈ L.attach, m i.1 1) * lam := by
      rw [Finset.sum_mul, Finset.sum_attach L (fun i ↦ m i 1 * lam), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : S.lowerPiggyback i j_p = true <;> simp [h]
    rw [hi₀_term, hL_sum, add_sub_cancel_left]
    calc
      lam⁻¹ * (m i₀ 1 * lam + (∑ x ∈ L.attach, m x.1 1) * lam) - ∑ x ∈ L.attach, m x.1 1
          = lam⁻¹ * (lam * (m i₀ 1 + ∑ x ∈ L.attach, m x.1 1)) - ∑ x ∈ L.attach, m x.1 1 := by
            ring
      _ = (m i₀ 1 + ∑ x ∈ L.attach, m x.1 1) - ∑ x ∈ L.attach, m x.1 1 := by
            rw [inv_mul_cancel_left₀ hlam]
      _ = m i₀ 1 := add_sub_cancel_right _ _
  ext s
  fin_cases s
  · simpa [recover, y₀] using hrecA_eq
  · simpa [recover, y₀] using hrecB_eq

/-- Canonical download profile $\beta : \{\text{Fin.castAdd } r \, i_0\}^c \to \mathbb{N}$ for
systematic node $i_0 \in \text{Fin } k$ under `canonicalBPDSchedule k r` ($2 \le r$). -/
def canonicalSystematicRepairProfile {k r : ℕ} (hr : 2 ≤ r) (i₀ : Fin k) :
    ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) → ℕ :=
  if hi₀ : i₀.1 < alpha1 k then
    upperRepairProfile (canonicalBPDSchedule k r) (canonicalUpperParityCol hr i₀ hi₀) i₀
  else
    lowerRepairProfile (canonicalBPDSchedule k r)
      (canonicalLowerParityCol hr i₀ (Nat.le_of_not_lt hi₀)) i₀

/-- The total download bandwidth of `canonicalSystematicRepairProfile hr i₀` across all $n - 1$
surviving nodes equals $\gamma_{i_0} = \text{nodeRepairBandwidth } k \, r \, i_0$. -/
theorem sum_canonicalSystematicRepairProfile_eq {k r : ℕ} (hr : 2 ≤ r) (i₀ : Fin k) :
    (∑ x : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))),
      canonicalSystematicRepairProfile hr i₀ x) = nodeRepairBandwidth k r i₀ := by
  unfold canonicalSystematicRepairProfile
  by_cases hi₀ : i₀.1 < alpha1 k
  · simp only [hi₀, ↓reduceDIte, nodeRepairBandwidth_of_lt hi₀]
    rw [sum_upperRepairProfile_eq (canonicalBPDSchedule k r)
      (canonicalBPDSchedule_upperPiggyback_canonicalUpperParityCol hr i₀ hi₀),
      card_filter_upperPiggyback_canonicalUpperParityCol hr i₀ hi₀]
  · have hge : alpha1 k ≤ i₀.1 := Nat.le_of_not_lt hi₀
    simp only [hi₀, ↓reduceDIte, nodeRepairBandwidth_of_ge hge]
    rw [sum_lowerRepairProfile_eq (canonicalBPDSchedule k r)
      (canonicalBPDSchedule_lowerPiggyback_canonicalLowerParityCol hr i₀ hge),
      card_filter_lowerPiggyback_canonicalLowerParityCol hr i₀ hge]

/-- Every systematic node $\text{Fin.castAdd } r \, i_0$ of `bpdArrayCode P (canonicalBPDSchedule k
r) lam` admits linear exact repair (`TauCeti.HasLinearRepair`) from all $n - 1$ remaining helper
nodes under `canonicalSystematicRepairProfile hr i₀`. -/
theorem hasLinearRepair_bpdArrayCode_systematic
    {P : Matrix (Fin k) (Fin r) F} (hP : P.IsTotallyNonsingular)
    {lam : F} (hlam : lam ≠ 0) (hr : 2 ≤ r) (i₀ : Fin k) :
    TauCeti.HasLinearRepair (bpdArrayCode P (canonicalBPDSchedule k r) lam)
      (Fin.castAdd r i₀) ({Fin.castAdd r i₀}ᶜ)
      (canonicalSystematicRepairProfile hr i₀) := by
  unfold canonicalSystematicRepairProfile
  by_cases hi₀ : i₀.1 < alpha1 k
  · simp only [hi₀, ↓reduceDIte]
    exact hasLinearRepair_of_upperPiggyback hP (canonicalBPDSchedule k r) lam
      (canonicalBPDSchedule_upperPiggyback_canonicalUpperParityCol hr i₀ hi₀)
  · have hge : alpha1 k ≤ i₀.1 := Nat.le_of_not_lt hi₀
    simp only [hi₀, ↓reduceDIte]
    exact hasLinearRepair_of_lowerPiggyback hP (canonicalBPDSchedule k r) hlam
      (canonicalBPDSchedule_lowerPiggyback_canonicalLowerParityCol hr i₀ hge)

/-- Every systematic node $i_0 \in \text{Fin } k$ of `bpdArrayCode P (canonicalBPDSchedule k r) lam`
admits a genuine linear exact repair scheme (`TauCeti.HasLinearRepair`) from helper set
$D = \{\text{Fin.castAdd } r \, i_0\}^c$ achieving total repair bandwidth
$\sum_{x : D} \beta(x) = \text{nodeRepairBandwidth } k \, r \, i_0 = \gamma_{i_0}$. -/
theorem hasLinearRepair_systematic_node
    {P : Matrix (Fin k) (Fin r) F} (hP : P.IsTotallyNonsingular)
    {lam : F} (hlam : lam ≠ 0) (hr : 2 ≤ r) (i₀ : Fin k) :
    ∃ β : ({Fin.castAdd r i₀}ᶜ : Set (Fin (k + r))) → ℕ,
      TauCeti.HasLinearRepair (bpdArrayCode P (canonicalBPDSchedule k r) lam)
        (Fin.castAdd r i₀) ({Fin.castAdd r i₀}ᶜ) β ∧
      (∑ x, β x) = nodeRepairBandwidth k r i₀ :=
  ⟨canonicalSystematicRepairProfile hr i₀,
    hasLinearRepair_bpdArrayCode_systematic hP hlam hr i₀,
    sum_canonicalSystematicRepairProfile_eq hr i₀⟩

end LinearRepair

/-! ### 4. Example 1 ($(9, 6; 2)$ code) and Section V.A Table III evaluations -/

/-- **Example 1** (`\label{sb1}`, Section II.B): exact per-node systematic repair bandwidths
$\gamma_0 = 7, \gamma_1 = 8, \gamma_2 = 8, \gamma_3 = 7, \gamma_4 = 8, \gamma_5 = 8$, average
repair bandwidth $\gamma = 23 / 3$, average repair bandwidth ratio $\rho = 23 / 36$, and repair
bandwidth savings $1 - \rho = 13 / 36$ ($\approx 36.1\%$) for the $(9, 6; 2)$ BPD code
($k = 6, r = 3$). -/
theorem example_9_6_repairBandwidth :
    nodeRepairBandwidth 6 3 0 = 7 ∧
    nodeRepairBandwidth 6 3 1 = 8 ∧
    nodeRepairBandwidth 6 3 2 = 8 ∧
    nodeRepairBandwidth 6 3 3 = 7 ∧
    nodeRepairBandwidth 6 3 4 = 8 ∧
    nodeRepairBandwidth 6 3 5 = 8 ∧
    totalRepairBandwidth 6 3 = 46 ∧
    avgRepairBandwidth 6 3 = 23 / 3 ∧
    avgRepairBandwidthRatio 6 3 = 23 / 36 ∧
    1 - avgRepairBandwidthRatio 6 3 = 13 / 36 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · unfold avgRepairBandwidth
    have h : totalRepairBandwidth 6 3 = 46 := by decide
    rw [h]
    norm_num
  · unfold avgRepairBandwidthRatio avgRepairBandwidth
    have h : totalRepairBandwidth 6 3 = 46 := by decide
    rw [h]
    norm_num
  · unfold avgRepairBandwidthRatio avgRepairBandwidth
    have h : totalRepairBandwidth 6 3 = 46 := by decide
    rw [h]
    norm_num

/-- **Section V.A, Table III**: exact average repair bandwidth ratios $\rho$ for $(9, 6; 2)$,
$(11, 8; 2)$, $(12, 8; 2)$, and $(14, 10; 2)$ BPD codes, their strict improvements over the
Rashmi–Shah–Ramchandran piggybacking codes (`25/36`, `11/16`, `21/32`, `27/40`), and the $41\%$
repair bandwidth savings ($1 - \rho(10, 4) = 41 / 100$) for $(14, 10; 2)$ highlighted in the
Abstract and Section V.A. -/
theorem table_III_avgRepairBandwidthRatio_comparisons :
    (avgRepairBandwidthRatio 6 3 = 23 / 36 ∧ avgRepairBandwidthRatio 6 3 < 25 / 36) ∧
    (avgRepairBandwidthRatio 8 3 = 5 / 8 ∧ avgRepairBandwidthRatio 8 3 < 11 / 16) ∧
    (avgRepairBandwidthRatio 8 4 = 19 / 32 ∧ avgRepairBandwidthRatio 8 4 < 21 / 32) ∧
    (avgRepairBandwidthRatio 10 4 = 59 / 100 ∧ avgRepairBandwidthRatio 10 4 < 27 / 40 ∧
      1 - avgRepairBandwidthRatio 10 4 = 41 / 100) := by
  have h63 : totalRepairBandwidth 6 3 = 46 := by decide
  have h83 : totalRepairBandwidth 8 3 = 80 := by decide
  have h84 : totalRepairBandwidth 8 4 = 76 := by decide
  have h104 : totalRepairBandwidth 10 4 = 118 := by decide
  unfold avgRepairBandwidthRatio avgRepairBandwidth
  rw [h63, h83, h84, h104]
  norm_num

end Papers.arxiv_2502_07368
