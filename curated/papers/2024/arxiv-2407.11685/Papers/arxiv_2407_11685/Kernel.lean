module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, "Deconvolution with a
   Box", arXiv:2407.11685, https://arxiv.org/abs/2407.11685. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2407_11685.Defs

/-!
# Recursive Filter Identity and Kernel Characterization of Box Convolution

Formalizes the recursive filter identity for regular box convolution and the exact algebraic
characterization of $\ker(A)$ and $\ker(B)$, including $\ker(B) \subseteq \ker(A)$,
$\ker(B) = \ker(A)$ when $k \mid n$, and $\dim(\ker(A)) = k - 1$.

## Main declarations

- `Papers.arxiv_2407_11685.regularBoxMatrix_mulVec_succ`: recursive filter identity
  $(Ax)_{i+1} = (Ax)_i + x_{i+k} - x_i$.
- `Papers.arxiv_2407_11685.mem_ker_regularBoxMatrix_iff`: Proposition 1, characterizing
  $z \in \ker(A)$ via $k$-periodicity and zero block sum.
- `Papers.arxiv_2407_11685.ker_circularBoxMatrix_le_regularBoxMatrix`: Observation 1,
  $\ker(B) \subseteq \ker(A)$.
- `Papers.arxiv_2407_11685.ker_circularBoxMatrix_eq_regularBoxMatrix_of_dvd`: Observation 2,
  $\ker(B) = \ker(A)$ when $k \mid n$.
- `Papers.arxiv_2407_11685.finrank_ker_regularBoxMatrix`: Observation 3,
  $\dim_{\mathbb{R}}(\ker(A)) = k - 1$.

## Source correspondence

- `box2.tex` (`arXiv:2407.11685`), lines 111–145: recursive filter
  formula, Proposition 1 (`prop` at line 117), Observation 1 (`obs` at line 131), Observation 2
  (`obs` at line 135), and Observation 3 (`obs` at line 142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11685

open scoped BigOperators Matrix

/-- Cyclic shift sum identity: summing a function on `Fin k` over `(i + r) % k` equals summing it
over `Fin k`. -/
private theorem sum_fin_shift_mod {k : ℕ} (hk1 : 1 ≤ k) (i : ℕ) (f : Fin k → ℝ) :
    (∑ r : Fin k, f ⟨(i + r.val) % k, Nat.mod_lt _ (by omega)⟩) = ∑ s : Fin k, f s := by
  refine Finset.sum_bij
    (fun r _ ↦ (⟨(i + r.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro _ _
    simp
  · intro r₁ _ r₂ _ hEq
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    have hmod : (i + r₁.val) ≡ (i + r₂.val) [MOD k] := hval
    have hr : r₁.val ≡ r₂.val [MOD k] := Nat.ModEq.add_left_cancel' i hmod
    ext
    rw [← Nat.mod_eq_of_lt r₁.isLt, ← Nat.mod_eq_of_lt r₂.isLt]
    exact hr
  · intro s _
    let r : Fin k := ⟨(s.val + k - i % k) % k, Nat.mod_lt _ (by omega)⟩
    refine ⟨r, Finset.mem_univ r, ?_⟩
    ext
    dsimp [r]
    have himod : i % k < k := Nat.mod_lt i (by omega)
    have h1 : (i + (s.val + k - i % k) % k) % k = (i % k + (s.val + k - i % k)) % k := by
      simp [Nat.add_mod]
    rw [h1]
    have h2 : i % k + (s.val + k - i % k) = k + s.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt s.isLt]
  · intro _ _
    rfl

/-- Recursive filter relation for regular box convolution:
$(Ax)_{i+1} = (Ax)_i + x_{i+k} - x_i$ for $1 \le k \le n$ and $i + k < n$. -/
theorem regularBoxMatrix_mulVec_succ {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℝ)
    (i : ℕ) (hik : i + k < n) :
    (regularBoxMatrix n k *ᵥ x) ⟨i + 1, by omega⟩ =
      (regularBoxMatrix n k *ᵥ x) ⟨i, by omega⟩ + x ⟨i + k, hik⟩ - x ⟨i, by omega⟩ := by
  rw [regularBoxMatrix_mulVec_eq_sum_fin hkn, regularBoxMatrix_mulVec_eq_sum_fin hkn]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hmid :
      (∑ j : Fin m, x ⟨i + 1 + j.castSucc.val, by omega⟩) =
        ∑ j : Fin m, x ⟨i + j.succ.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hlast :
      x ⟨i + 1 + (Fin.last m).val, by omega⟩ = x ⟨i + (m + 1), hik⟩ := by
    congr 1
    ext
    simp only [Fin.val_last]
    omega
  have hzero :
      x ⟨i + (0 : Fin (m + 1)).val, by omega⟩ = x ⟨i, by omega⟩ := by
    congr 1
  rw [hmid, hlast, hzero]
  ring

/-- **Proposition 1**: For $1 \le k \le n$, a vector $z \in \mathbb{R}^n$ lies in $\ker(A)$ if
and only if $z_j = z_{j \bmod k}$ for all $j$ and $\sum_{r=0}^{k-1} z_r = 0$. -/
theorem mem_ker_regularBoxMatrix_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (z : Fin n → ℝ) :
    z ∈ LinearMap.ker (regularBoxMatrix n k).mulVecLin ↔
      (∀ j : Fin n,
        z j = z ⟨j.val % k, Nat.lt_of_lt_of_le (Nat.mod_lt j.val (by omega)) hkn⟩) ∧
      (∑ r : Fin k, z ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkn⟩) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hz
    have hstep : ∀ (m : ℕ) (hmk : m + k < n), z ⟨m + k, hmk⟩ = z ⟨m, by omega⟩ := by
      intro m hmk
      have hrec := regularBoxMatrix_mulVec_succ hk1 hkn z m hmk
      have h0 : (regularBoxMatrix n k *ᵥ z) ⟨m, by omega⟩ = 0 := congrFun hz _
      have h1 : (regularBoxMatrix n k *ᵥ z) ⟨m + 1, by omega⟩ = 0 := congrFun hz _
      linarith
    have hperiod : ∀ (q r : ℕ) (hr : r < k) (hqr : q * k + r < n),
        z ⟨q * k + r, hqr⟩ = z ⟨r, Nat.lt_of_lt_of_le hr hkn⟩ := by
      intro q
      induction q with
      | zero =>
        intro r hr hqr
        congr 1
        ext
        simp
      | succ q ih =>
        intro r hr hqr
        have hq1 : (q + 1) * k = q * k + k := Nat.succ_mul q k
        have hprev : q * k + r < n := by omega
        have heq1 : z ⟨(q + 1) * k + r, hqr⟩ = z ⟨(q * k + r) + k, by omega⟩ := by
          congr 1
          ext
          dsimp
          omega
        rw [heq1, hstep (q * k + r) (by omega), ih r hr hprev]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hjdiv : (j.val / k) * k + j.val % k = j.val := by
        simpa [Nat.mul_comm] using Nat.div_add_mod j.val k
      have h1 : z j = z ⟨(j.val / k) * k + j.val % k, by omega⟩ := by
        congr 1
        ext
        exact hjdiv.symm
      rw [h1]
      exact hperiod (j.val / k) (j.val % k) (Nat.mod_lt j.val (by omega)) (by omega)
    · have h0 : (regularBoxMatrix n k *ᵥ z) ⟨0, by omega⟩ = 0 := congrFun hz _
      rw [regularBoxMatrix_mulVec_eq_sum_fin hkn] at h0
      simpa using h0
  · rintro ⟨hper, hsum⟩
    ext i
    rw [Pi.zero_apply, regularBoxMatrix_mulVec_eq_sum_fin hkn]
    have hrewrite :
        (∑ r : Fin k, z ⟨i.val + r.val, by omega⟩) =
          ∑ r : Fin k,
            z ⟨(i.val + r.val) % k,
              Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact hper ⟨i.val + r.val, by omega⟩
    rw [hrewrite, sum_fin_shift_mod hk1 i.val (fun s : Fin k ↦ z ⟨s.val, by omega⟩)]
    exact hsum

/-- **Observation 1**: For $1 \le k \le n$, $\ker(B) \subseteq \ker(A)$. -/
theorem ker_circularBoxMatrix_le_regularBoxMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    LinearMap.ker (circularBoxMatrix n k).mulVecLin ≤
      LinearMap.ker (regularBoxMatrix n k).mulVecLin := by
  intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
  ext i
  rw [Pi.zero_apply]
  have hi : (circularBoxMatrix n k *ᵥ z) (Fin.castLE (by omega) i) = 0 := congrFun hz _
  rw [← hi]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [regularBoxMatrix_eq_circularBoxMatrix_castLE hk1 hkn]

/-- **Observation 2**: When $1 \le k \le n$ and $k \mid n$, $\ker(B) = \ker(A)$. -/
theorem ker_circularBoxMatrix_eq_regularBoxMatrix_of_dvd {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    LinearMap.ker (circularBoxMatrix n k).mulVecLin =
      LinearMap.ker (regularBoxMatrix n k).mulVecLin := by
  refine le_antisymm (ker_circularBoxMatrix_le_regularBoxMatrix hk1 hkn) fun z hz ↦ ?_
  obtain ⟨hper, hsum⟩ := (mem_ker_regularBoxMatrix_iff hk1 hkn z).mp hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext i
  rw [Pi.zero_apply, circularBoxMatrix_mulVec_eq_sum_fin hk1 hkn]
  have hrewrite :
      (∑ r : Fin k, z ⟨(i.val + r.val) % n, Nat.mod_lt _ (by omega)⟩) =
        ∑ r : Fin k,
          z ⟨(i.val + r.val) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩ := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hper ⟨(i.val + r.val) % n, Nat.mod_lt _ (by omega)⟩]
    congr 1
    ext
    exact Nat.mod_mod_of_dvd (i.val + r.val) hdvd
  rw [hrewrite, sum_fin_shift_mod hk1 i.val (fun s : Fin k ↦ z ⟨s.val, by omega⟩)]
  exact hsum

/-- Linear functional summing the coordinates of a vector in $\mathbb{R}^k$. -/
private def sumCoordLin (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ r : Fin k, w r
  map_add' u v := Finset.sum_add_distrib
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Linear equivalence between $\ker(A)$ and $\{w \in \mathbb{R}^k \mid \sum_{r=0}^{k-1} w_r = 0\}$
for $1 \le k \le n$. -/
private def kerRegularEquivKerSum {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    LinearMap.ker (regularBoxMatrix n k).mulVecLin ≃ₗ[ℝ] LinearMap.ker (sumCoordLin k) where
  toFun z :=
    ⟨fun r : Fin k ↦ z.1 ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkn⟩, by
      rw [LinearMap.mem_ker]
      exact ((mem_ker_regularBoxMatrix_iff hk1 hkn z.1).mp z.2).2⟩
  invFun w :=
    ⟨fun j : Fin n ↦ w.1 ⟨j.val % k, Nat.mod_lt j.val (by omega)⟩, by
      rw [mem_ker_regularBoxMatrix_iff hk1 hkn]
      refine ⟨fun j ↦ ?_, ?_⟩
      · exact congrArg w.1 (Fin.ext (by simp))
      · have h1 :
            (∑ r : Fin k,
              w.1 ⟨r.val % k, Nat.mod_lt r.val (by omega)⟩) =
              ∑ r : Fin k, w.1 r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact congrArg w.1 (Fin.ext (Nat.mod_eq_of_lt r.isLt))
        rw [h1]
        exact LinearMap.mem_ker.mp w.2⟩
  map_add' u v := Subtype.ext <| funext fun _ ↦ rfl
  map_smul' c u := Subtype.ext <| funext fun _ ↦ rfl
  left_inv z := by
    ext j
    exact (((mem_ker_regularBoxMatrix_iff hk1 hkn z.1).mp z.2).1 j).symm
  right_inv w := by
    apply Subtype.ext
    funext r
    exact congrArg w.1 (Fin.ext (Nat.mod_eq_of_lt r.isLt))

/-- **Observation 3**: For $1 \le k \le n$, $\dim(\ker(A)) = k - 1$. -/
theorem finrank_ker_regularBoxMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Module.finrank ℝ (LinearMap.ker (regularBoxMatrix n k).mulVecLin) = k - 1 := by
  rw [(kerRegularEquivKerSum hk1 hkn).finrank_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumCoordLin k)
  have hsurj : Function.Surjective (sumCoordLin k) := by
    intro c
    refine ⟨fun r : Fin k ↦ if r.val = 0 then c else 0, ?_⟩
    simp only [sumCoordLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hrange : LinearMap.range (sumCoordLin k) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
  omega

end Papers.arxiv_2407_11685
