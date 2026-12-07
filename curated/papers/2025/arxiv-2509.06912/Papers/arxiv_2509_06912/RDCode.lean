module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Li, Wenjie Ma, Zhifang Zhang,
   "Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures",
   arXiv:2509.06912 (v1), https://arxiv.org/abs/2509.06912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06912.RDInvertible

/-!
# Section III-B: RD Convolutional Encoder and Delay Profile (Lemma 3)

This module formalizes the RD systematic convolutional encoder `rdEncoder` and Lemma 3
(`\label{RD}`, lines 359–391) of Zhipeng Li, Wenjie Ma, and Zhifang Zhang,
*Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
(`arXiv:2509.06912v1`):

1. **RD encoder `rdEncoder`**:
   Causality (`isCausalPacketEncoder_rdEncoder`) and systematicity
   (`isSystematicPacketEncoder_rdEncoder`).
2. **Vector-kernel consequence of Lemma 2**:
   `eq_zero_of_vecMul_rdTopMatrixP0`.
3. **Lemma 3 (`\label{RD}`, lines 359–391)**:
   The RD code satisfies the delay profile
   `(b₂, ..., b₂ [q times], b₂ + q, ..., b₂ + q [b₂ times], 2b₂ + q, ..., 2b₂ + q [b₂ times],`
   `..., pb₂ + q, ..., pb₂ + q [b₂ times])`, formalized via the three-case recovery analysis
   (Case 1: `1 ≤ j ≤ q` via `P'_0` and Lemma 2; Case 2: `q < j ≤ b₂ + q` via lower-triangular
   `P'_1`; Case 3: `b₂ + q < j ≤ pb₂ + q` via block-diagonal `P'_l`), yielding
   `hasBurstMatrixDelayProfile_rdCode`, `hasDelayProfile_rdCode`, and
   `hasDelayProfile_binaryRDCode`.
-/

@[expose] public section

namespace Papers.arxiv_2509_06912

open PaperLib.InformationTheory Matrix BigOperators

/-! ### RD Systematic Convolutional Encoder -/

/-- The systematic convolutional encoder `rdEncoder` of the RD code (\S III-B, line 296), mapping
relay packets `ℕ → Fin (T - b₁) → R` to destination coded packets
`ℕ → Fin ((T - b₁) + b₂) → R` with delay window `T - b₁`. -/
def rdEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    (ℕ → Fin (T - b₁) → R) → (ℕ → Fin ((T - b₁) + b₂) → R) :=
  convEncoder (rdParityMatrix b₁ b₂ T) (T - b₁)

/-- Causality of `rdEncoder`. -/
theorem isCausalPacketEncoder_rdEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    IsCausalPacketEncoder (rdEncoder (R := R) b₁ b₂ T) :=
  isCausalPacketEncoder_convEncoder _ _

/-- Systematicity of `rdEncoder`. -/
theorem isSystematicPacketEncoder_rdEncoder {R : Type*} [CommRing R] (b₁ b₂ T : ℕ) :
    IsSystematicPacketEncoder (Nat.le_add_right (T - b₁) b₂) (rdEncoder (R := R) b₁ b₂ T) :=
  isSystematicPacketEncoder_convEncoder _ _

/-- Vector-kernel consequence of Lemma 2: if `w₀ : Fin b₂ × Fin q → R` satisfies
`w₀ ᵥ* rdTopMatrixP0 b₁ b₂ T = 0`, then `w₀ = 0`. -/
theorem eq_zero_of_vecMul_rdTopMatrixP0 {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (w₀ : Fin b₂ × Fin (srQ b₁ b₂ T) → R)
    (hw₀ : ∀ vc : Fin (srQ b₁ b₂ T) × Fin b₂,
      (w₀ ᵥ* rdTopMatrixP0 (R := R) b₁ b₂ T) vc = 0) :
    ∀ ur : Fin b₂ × Fin (srQ b₁ b₂ T), w₀ ur = 0 := by
  have hw_perm : w₀ ᵥ* rdPermutedP0 (R := R) b₁ hb₂ T = 0 := by
    ext y
    exact hw₀ (rdP0Equiv b₁ hb₂ T y)
  intro ur
  have h1 := congr_fun (congr_arg (fun v ↦ v ᵥ* rdPermutedP0Inv (R := R) b₁ hb₂ T) hw_perm) ur
  rw [Matrix.vecMul_vecMul, rdPermutedP0_mul_inv hb₂, Matrix.vecMul_one, Matrix.zero_vecMul,
    Pi.zero_apply] at h1
  exact h1

/-! ### Delay Profile of the RD Code (Lemma 3) -/

/-- The delay profile of the RD code (Lemma 3, lines 359–373):
`rdDelayProfile b₁ b₂ T r` equals `b₂` for `0 ≤ r < q` (`q` coordinates) and
`((r - q) / b₂ + 1) * b₂ + q` for `q ≤ r < p * b₂ + q = T - b₁` (`b₂` coordinates of value
`l * b₂ + q` for each `1 ≤ l ≤ p`). -/
def rdDelayProfile (b₁ b₂ T : ℕ) (r : Fin (T - b₁)) : ℕ :=
  if r.1 < srQ b₁ b₂ T then b₂ else ((r.1 - srQ b₁ b₂ T) / b₂ + 1) * b₂ + srQ b₁ b₂ T

/-- On the first `q` coordinates `0 ≤ r < q`, `rdDelayProfile b₁ b₂ T r = b₂`. -/
theorem rdDelayProfile_eq_of_lt_srQ {b₁ b₂ T : ℕ} (r : Fin (T - b₁))
    (hr : r.1 < srQ b₁ b₂ T) :
    rdDelayProfile b₁ b₂ T r = b₂ := by
  dsimp only [rdDelayProfile]
  simp [hr]

/-- On the `l`-th block `(l - 1) * b₂ + q ≤ r < l * b₂ + q` (`1 ≤ l ≤ p`),
`rdDelayProfile b₁ b₂ T r = l * b₂ + q`. -/
theorem rdDelayProfile_eq_of_mem_block {b₁ b₂ T l : ℕ} (hb₂ : 0 < b₂) (hl : 1 ≤ l)
    (r : Fin (T - b₁))
    (hr₁ : (l - 1) * b₂ + srQ b₁ b₂ T ≤ r.1) (hr₂ : r.1 < l * b₂ + srQ b₁ b₂ T) :
    rdDelayProfile b₁ b₂ T r = l * b₂ + srQ b₁ b₂ T := by
  dsimp only [rdDelayProfile]
  have hnot : ¬ r.1 < srQ b₁ b₂ T := by omega
  simp only [hnot, ↓reduceIte]
  have hdiv : (r.1 - srQ b₁ b₂ T) / b₂ = l - 1 := by
    apply le_antisymm
    · exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hb₂).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hb₂).mpr (by omega)
  rw [hdiv, Nat.sub_add_cancel hl]

/-- For `b₁ + b₂ ≤ T` and `0 < b₂`, every coordinate delay in `rdDelayProfile b₁ b₂ T` is at most
`T - b₁`. -/
theorem rdDelayProfile_le_sub {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T)
    (r : Fin (T - b₁)) :
    rdDelayProfile b₁ b₂ T r ≤ T - b₁ := by
  dsimp only [rdDelayProfile]
  split_ifs with hr
  · omega
  · have hdecomp := sub_eq_srP_mul_add_srQ b₂ (by omega : b₁ < T)
    have hlt : r.1 - srQ b₁ b₂ T < srP b₁ b₂ T * b₂ := by omega
    have hdiv : (r.1 - srQ b₁ b₂ T) / b₂ + 1 ≤ srP b₁ b₂ T :=
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb₂).mpr hlt)
    calc
      ((r.1 - srQ b₁ b₂ T) / b₂ + 1) * b₂ + srQ b₁ b₂ T ≤
          srP b₁ b₂ T * b₂ + srQ b₁ b₂ T :=
        Nat.add_le_add_right (Nat.mul_le_mul_right b₂ hdiv) _
      _ = T - b₁ := hdecomp.symm

/-- Case 1a of Lemma 3 (lines 376–380): for `u.1 < q` and `r.1 < q`, column `(v, c) = (u.1, r.1)`
of `recoveryMatrix (rdParityMatrix b₁ b₂ T) b₂ (T - b₁)` directly isolates `w (u, r) = 0` with
delay `b₂`. -/
theorem rdCode_recover_case1_direct {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T)
    (u : Fin b₂) (hu : u.1 < srQ b₁ b₂ T)
    (r : Fin (T - b₁)) (hr : r.1 < srQ b₁ b₂ T)
    (w : Fin b₂ × Fin (T - b₁) → R)
    (hw : ∀ (v : Fin (T - b₁)) (c : Fin b₂),
      b₂ + v.1 ≤ u.1 + rdDelayProfile b₁ b₂ T r →
      (w ᵥ* recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)) (v, c) = 0) :
    w (u, r) = 0 := by
  have hq_le_b₂ : srQ b₁ b₂ T ≤ b₂ := srQ_le b₁ hb₂ T
  have hq_le_Tb₁ : srQ b₁ b₂ T ≤ T - b₁ := by omega
  let v : Fin (T - b₁) := ⟨u.1, by omega⟩
  let c : Fin b₂ := ⟨r.1, by omega⟩
  have hbv : b₂ + v.1 ≤ u.1 + rdDelayProfile b₁ b₂ T r := by
    rw [rdDelayProfile_eq_of_lt_srQ r hr]
    dsimp only [v]
    omega
  have hzero := hw v c hbv
  have hcol :
      (w ᵥ* recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)) (v, c) = w (u, r) := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (u, r)]
    · change w (u, r) *
          recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) u v r c = w (u, r)
      rw [recoveryBlock_apply]
      dsimp only [v, c]
      have hlag : b₂ + u.1 - u.1 = b₂ := Nat.add_sub_cancel _ _
      have hle : b₂ ≤ T - b₁ := by omega
      rw [hlag]
      simp only [hle, ↓reduceIte]
      rw [rdParityMatrix_rule_II]
      simp [hr]
    · intro ur' _ hur'
      change w ur' *
          recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) ur'.1 v ur'.2 c = 0
      rw [recoveryBlock_apply]
      split_ifs with hle
      · by_cases hr'_lt : ur'.2.1 < srQ b₁ b₂ T
        · have hi_lt : b₂ + v.1 - ur'.1.1 < b₂ + srQ b₁ b₂ T := by
            dsimp only [v]
            omega
          let r'₀ : Fin (srQ b₁ b₂ T) := ⟨ur'.2.1, hr'_lt⟩
          have hr'_eq : Fin.castLE hq_le_Tb₁ r'₀ = ur'.2 := rfl
          rw [← hr'_eq, ← rdTopBlock_eq_rdParityMatrix_castLE hq_le_Tb₁ hi_lt]
          have htop := rdTopMatrixP0_apply_of_lt_srQ (R := R) (b₁ := b₁) (b₂ := b₂) (T := T)
            (ur'.1, r'₀) (⟨u.1, hu⟩, c) hr
          rw [rdTopMatrixP0_apply] at htop
          rw [htop]
          have hnot : ¬ (ur'.1.1 = u.1 ∧ r'₀.1 = c.1) := by
            rintro ⟨h1, h2⟩
            exact hur' (Prod.ext (Fin.ext h1) (Fin.ext h2))
          simp [hnot]
        · have hi_lt : b₂ + v.1 - ur'.1.1 < b₂ + srQ b₁ b₂ T := by
            dsimp only [v]
            omega
          rw [rdParityMatrix_eq_zero_of_lt_of_ge_srQ hi_lt ur'.2 (not_lt.mp hr'_lt) c, mul_zero]
      · exact mul_zero _
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rwa [← hcol]

/-- Case 1 (full) of Lemma 3 (lines 376–380): whenever all parity packets up to time
`t + b₂ + q - 1` (i.e. all column blocks `v < q`) are observed, Lemma 2
forces `w (u', r') = 0` for all `u' ∈ Fin b₂` and `r' < q`. -/
theorem rdCode_recover_all_top_q {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T)
    (w : Fin b₂ × Fin (T - b₁) → R)
    (hw : ∀ (v : Fin (T - b₁)) (c : Fin b₂), v.1 < srQ b₁ b₂ T →
      (w ᵥ* recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)) (v, c) = 0) :
    ∀ (u' : Fin b₂) (r' : Fin (T - b₁)), r'.1 < srQ b₁ b₂ T → w (u', r') = 0 := by
  have hq_le_b₂ : srQ b₁ b₂ T ≤ b₂ := srQ_le b₁ hb₂ T
  have hq_le_Tb₁ : srQ b₁ b₂ T ≤ T - b₁ := by omega
  let w₀ : Fin b₂ × Fin (srQ b₁ b₂ T) → R := fun ur ↦ w (ur.1, Fin.castLE hq_le_Tb₁ ur.2)
  have hw₀ : ∀ vc : Fin (srQ b₁ b₂ T) × Fin b₂,
      (w₀ ᵥ* rdTopMatrixP0 (R := R) b₁ b₂ T) vc = 0 := by
    intro ⟨v₀, c⟩
    let v : Fin (T - b₁) := Fin.castLE hq_le_Tb₁ v₀
    have hv_val : v.1 = v₀.1 := rfl
    have hv : v.1 < srQ b₁ b₂ T := v₀.2
    have hzero := hw v c hv
    rw [← hzero]
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    have hi_lt : b₂ + v₀.1 - u'.1 < b₂ + srQ b₁ b₂ T := by
      have := v₀.2
      omega
    have hsplit :
        (∑ r' : Fin (T - b₁),
          w (u', r') * recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)
            (u', r') (v, c)) =
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin (T - b₁) ↦ r'.1 < srQ b₁ b₂ T),
          w (u', r') * recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)
            (u', r') (v, c) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      split_ifs with hr'
      · rfl
      · change w (u', r') *
            recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) u' v r' c = 0
        rw [recoveryBlock_apply]
        split_ifs with hle
        · rw [hv_val, rdParityMatrix_eq_zero_of_lt_of_ge_srQ hi_lt r' (not_lt.mp hr') c, mul_zero]
        · exact mul_zero _
    rw [hsplit]
    refine Finset.sum_bij (fun r₀ _ ↦ Fin.castLE hq_le_Tb₁ r₀) ?_ ?_ ?_ ?_
    · intro r₀ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, r₀.2⟩
    · intro r₁ _ r₂ _ heq
      have hval : (Fin.castLE hq_le_Tb₁ r₁).1 = (Fin.castLE hq_le_Tb₁ r₂).1 :=
        congr_arg Fin.val heq
      exact Fin.ext hval
    · intro r' hr'
      rw [Finset.mem_filter] at hr'
      exact ⟨⟨r'.1, hr'.2⟩, Finset.mem_univ _, rfl⟩
    · intro r₀ _
      dsimp only [w₀]
      rw [rdTopMatrixP0_apply]
      congr 1
      change rdTopBlock (R := R) b₁ b₂ T (b₂ + v₀.1 - u'.1) r₀ c =
        recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) u' v
          (Fin.castLE hq_le_Tb₁ r₀) c
      rw [rdTopBlock_eq_rdParityMatrix_castLE hq_le_Tb₁ hi_lt r₀ c, recoveryBlock_apply, hv_val]
      split_ifs with hle
      · rfl
      · have hgt : T - b₁ < b₂ + v₀.1 - u'.1 := not_le.mp hle
        exact rdParityMatrix_eq_zero_of_gt_of_lt (by omega) hi_lt _ _
  intro u' r' hr'
  exact eq_zero_of_vecMul_rdTopMatrixP0 hb₂ w₀ hw₀ (u', ⟨r'.1, hr'⟩)

/-- Matrix-level burst recovery delay profile theorem for the RD code (Lemma 3,
lines 374–391). -/
theorem hasBurstMatrixDelayProfile_rdCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T) :
    HasBurstMatrixDelayProfile (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)
      (rdDelayProfile b₁ b₂ T) := by
  have hq0 : 0 < srQ b₁ b₂ T := srQ_pos b₁ b₂ T
  have hq_le_b₂ : srQ b₁ b₂ T ≤ b₂ := srQ_le b₁ hb₂ T
  have hdecomp : T - b₁ = srP b₁ b₂ T * b₂ + srQ b₁ b₂ T :=
    sub_eq_srP_mul_add_srQ b₂ (by omega)
  refine ⟨rdDelayProfile_le_sub hb₂ hT, fun u r w hw ↦ ?_⟩
  by_cases hr_q : r.1 < srQ b₁ b₂ T
  · -- Case 1: 0 ≤ r < q (1 ≤ j ≤ q)
    by_cases hu_q : u.1 < srQ b₁ b₂ T
    · exact rdCode_recover_case1_direct hb₂ hT u hu_q r hr_q w hw
    · refine rdCode_recover_all_top_q hb₂ hT w (fun v c hv ↦ hw v c ?_) u r hr_q
      rw [rdDelayProfile_eq_of_lt_srQ r hr_q]
      omega
  · -- Cases 2 and 3: q ≤ r < p * b₂ + q
    let l := (r.1 - srQ b₁ b₂ T) / b₂ + 1
    have hl₁ : 1 ≤ l := Nat.le_add_left 1 _
    have hl₂ : l ≤ srP b₁ b₂ T := by
      have hlt : r.1 - srQ b₁ b₂ T < srP b₁ b₂ T * b₂ := by omega
      exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hb₂).mpr hlt)
    have hrd : rdDelayProfile b₁ b₂ T r = l * b₂ + srQ b₁ b₂ T := by
      dsimp only [rdDelayProfile, l]
      simp [hr_q]
    have htop0 : ∀ (u' : Fin b₂) (r' : Fin (T - b₁)),
        r'.1 < srQ b₁ b₂ T → w (u', r') = 0 := by
      refine rdCode_recover_all_top_q hb₂ hT w fun v c hv ↦ hw v c ?_
      rw [hrd]
      have hlb : b₂ ≤ l * b₂ := by simpa using Nat.mul_le_mul_right b₂ hl₁
      omega
    let v : Fin (T - b₁) := ⟨(l - 1) * b₂ + srQ b₁ b₂ T + u.1, by
      have hle : (l - 1) * b₂ + b₂ ≤ srP b₁ b₂ T * b₂ := by
        have : l * b₂ ≤ srP b₁ b₂ T * b₂ := Nat.mul_le_mul_right b₂ hl₂
        have hmul : (l - 1) * b₂ + b₂ = l * b₂ := by
          calc
            (l - 1) * b₂ + b₂ = (l - 1 + 1) * b₂ := by ring
            _ = l * b₂ := by rw [Nat.sub_add_cancel hl₁]
        omega
      have := u.2
      omega⟩
    let c : Fin b₂ := ⟨(r.1 - srQ b₁ b₂ T) % b₂, Nat.mod_lt _ hb₂⟩
    have hbv : b₂ + v.1 ≤ u.1 + rdDelayProfile b₁ b₂ T r := by
      rw [hrd]
      dsimp only [v]
      have hmul : b₂ + (l - 1) * b₂ = l * b₂ := by
        calc
          b₂ + (l - 1) * b₂ = (l - 1 + 1) * b₂ := by ring
          _ = l * b₂ := by rw [Nat.sub_add_cancel hl₁]
      omega
    have hzero := hw v c hbv
    have hcol :
        (w ᵥ* recoveryMatrix (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁)) (v, c) = w (u, r) := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_eq_single (u, r)]
      · change w (u, r) *
            recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) u v r c = w (u, r)
        rw [recoveryBlock_apply]
        have hlag : b₂ + v.1 - u.1 = l * b₂ + srQ b₁ b₂ T := by
          dsimp only [v]
          have hmul : b₂ + (l - 1) * b₂ = l * b₂ := by
            calc
              b₂ + (l - 1) * b₂ = (l - 1 + 1) * b₂ := by ring
              _ = l * b₂ := by rw [Nat.sub_add_cancel hl₁]
          omega
        have hle : l * b₂ + srQ b₁ b₂ T ≤ T - b₁ := by
          have : l * b₂ ≤ srP b₁ b₂ T * b₂ := Nat.mul_le_mul_right b₂ hl₂
          omega
        rw [hlag]
        simp only [hle, ↓reduceIte]
        rw [rdParityMatrix_rule_I hb₂ hl₁ hl₂ r c]
        have hr_eq : r.1 = (l - 1) * b₂ + srQ b₁ b₂ T + c.1 := by
          dsimp only [l, c]
          rw [Nat.add_sub_cancel _ 1]
          have hdm := Nat.div_add_mod (r.1 - srQ b₁ b₂ T) b₂
          rw [Nat.mul_comm] at hdm
          omega
        simp [hr_eq]
      · intro ur' _ hur'
        change w ur' *
            recoveryBlock (rdParityMatrix (R := R) b₁ b₂ T) b₂ (T - b₁) ur'.1 v ur'.2 c = 0
        by_cases hr'_q : ur'.2.1 < srQ b₁ b₂ T
        · rw [htop0 ur'.1 ur'.2 hr'_q, zero_mul]
        · rw [recoveryBlock_apply]
          split_ifs with hle
          · by_cases hu_eq : ur'.1 = u
            · subst hu_eq
              have hlag : b₂ + v.1 - ur'.1.1 = l * b₂ + srQ b₁ b₂ T := by
                dsimp only [v]
                have hmul : b₂ + (l - 1) * b₂ = l * b₂ := by
                  calc
                    b₂ + (l - 1) * b₂ = (l - 1 + 1) * b₂ := by ring
                    _ = l * b₂ := by rw [Nat.sub_add_cancel hl₁]
                omega
              rw [hlag, rdParityMatrix_rule_I hb₂ hl₁ hl₂ ur'.2 c]
              have hr_eq : r.1 = (l - 1) * b₂ + srQ b₁ b₂ T + c.1 := by
                dsimp only [l, c]
                rw [Nat.add_sub_cancel _ 1]
                have hdm := Nat.div_add_mod (r.1 - srQ b₁ b₂ T) b₂
                rw [Nat.mul_comm] at hdm
                omega
              rw [← hr_eq]
              have hnot_r : ur'.2.1 ≠ r.1 := fun hval ↦ hur' (Prod.ext rfl (Fin.ext hval))
              simp [hnot_r]
            · have hu_ne : ur'.1.1 ≠ u.1 := fun h ↦ hu_eq (Fin.ext h)
              by_cases hi_lt : b₂ + v.1 - ur'.1.1 < b₂ + srQ b₁ b₂ T
              · rw [rdParityMatrix_eq_zero_of_lt_of_ge_srQ hi_lt ur'.2 (not_lt.mp hr'_q) c,
                  mul_zero]
              · have hi_ge : b₂ + srQ b₁ b₂ T ≤ b₂ + v.1 - ur'.1.1 := not_lt.mp hi_lt
                have hnot_mod : (b₂ + v.1 - ur'.1.1 - srQ b₁ b₂ T) % b₂ ≠ 0 := by
                  dsimp only [v]
                  have heq_mul : b₂ + ((l - 1) * b₂ + srQ b₁ b₂ T + u.1) - ur'.1.1 -
                      srQ b₁ b₂ T = b₂ * (l - 1) + (b₂ + u.1 - ur'.1.1) := by
                    have := ur'.1.2
                    rw [Nat.mul_comm]
                    omega
                  rw [heq_mul, Nat.mul_add_mod]
                  have hu1 := u.2
                  have hu2 := ur'.1.2
                  rcases lt_or_gt_of_ne hu_ne with hlt | hgt
                  · have hsplit : b₂ + u.1 - ur'.1.1 = (u.1 - ur'.1.1) + b₂ := by omega
                    rw [hsplit, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega : u.1 - ur'.1.1 < b₂)]
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega : b₂ + u.1 - ur'.1.1 < b₂)]
                    omega
                rw [rdParityMatrix_eq_zero_of_ge_of_mod_ne_zero hi_ge hnot_mod ur'.2 c, mul_zero]
          · exact mul_zero _
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rwa [← hcol]

/-- **Lemma 3 (`\label{RD}`, lines 359–391)**: For `0 < b₂` and `b₁ + b₂ ≤ T`, the RD code defined
by rules (I)–(IV) satisfies the delay profile `rdDelayProfile b₁ b₂ T`. -/
theorem hasDelayProfile_rdCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T) :
    HasDelayProfile b₂ (T - b₁) (rdEncoder (R := R) b₁ b₂ T) (rdDelayProfile b₁ b₂ T) :=
  hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile _ _ _ _
    (hasBurstMatrixDelayProfile_rdCode hb₂ hT)

/-- Binary specialization of **Lemma 3** over `ZMod 2`. -/
theorem hasDelayProfile_binaryRDCode {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T) :
    HasDelayProfile b₂ (T - b₁) (rdEncoder (R := ZMod 2) b₁ b₂ T) (rdDelayProfile b₁ b₂ T) :=
  hasDelayProfile_rdCode hb₂ hT

/-- The RD code is a canonical `(b₂, T - b₁)` streaming code (`IsStreamingCode 0 b₂ (T - b₁)`)
in `PaperLib.InformationTheory.StreamingCode.Basic`. -/
theorem isStreamingCode_rdCode {R : Type*} [CommRing R] {b₁ b₂ T : ℕ}
    (hb₂ : 0 < b₂) (hT : b₁ + b₂ ≤ T) :
    IsStreamingCode 0 b₂ (T - b₁) (rdEncoder (R := R) b₁ b₂ T) :=
  (hasDelayProfile_rdCode hb₂ hT).isStreamingCode_zero
    (isCausalPacketEncoder_rdEncoder b₁ b₂ T)

end Papers.arxiv_2509_06912
