module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Heddes, Igor Nunes, Tony Givargis,
   Alexandru Nicolau, Alex Veidenbaum, "Hyperdimensional Hashing: A Robust and Efficient Dynamic
   Hash Table", arXiv:2205.07850, https://arxiv.org/abs/2205.07850. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07850.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypervector Geometry, Cosine Similarity, and Bit-Flip Stability (`arXiv:2205.07850`)

Establishes the exact Euclidean and Hamming geometry of binary/bipolar hypervectors used in
Sections 2.3, 3, 4, and 5.3 of `main.tex` (`arXiv:2205.07850`),
under standard Lean axioms:

* Exact norm `‖bipolarEmbed u‖ = √d` and inner product
  `⟪bipolarEmbed u, bipolarEmbed v⟫_ℝ = d - 2 * hammingDist u v`.
* Exact cosine-similarity identity `bipolarCosSim u v = 1 - 2 * hammingDist u v / d` (`0 < d`),
  bounds in `[-1, 1]`, symmetry, and XOR-binding invariance.
* Exact order-equivalence among bipolar cosine similarity, linear inverse Hamming similarity,
  reciprocal inverse Hamming similarity, and Hamming distance minimization (Section 3, Eq. (2),
  `main.tex:374-377`).
* Lipschitz stability of Hamming distance and bipolar cosine similarity under bit-flip errors
  (Section 5.3, `main.tex:476-481`).
-/

public section

namespace Papers.arxiv_2205_07850

/-! ### 1. Norm and Inner Product of Bipolar Embeddings -/

/-- Squared Euclidean norm of every `d`-dimensional bipolar hypervector equals `d`. -/
theorem norm_sq_bipolarEmbed {d : ℕ} (u : Hypervector d) :
    ‖bipolarEmbed u‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- Euclidean norm of every `d`-dimensional bipolar hypervector equals `√d`. -/
theorem norm_bipolarEmbed {d : ℕ} (u : Hypervector d) :
    ‖bipolarEmbed u‖ = Real.sqrt (d : ℝ) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg d) (norm_nonneg _)]
  exact (norm_sq_bipolarEmbed u).symm

/-- Exact inner product formula for bipolar hypervectors in terms of Hamming distance:
`⟪bipolarEmbed u, bipolarEmbed v⟫_ℝ = d - 2 * hammingDist u v`. -/
theorem inner_bipolarEmbed {d : ℕ} (u v : Hypervector d) :
    inner ℝ (bipolarEmbed u) (bipolarEmbed v) = (d : ℝ) - 2 * (hammingDist u v : ℝ) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d,
      inner ℝ (bipolarEmbed u i) (bipolarEmbed v i) =
        (1 : ℝ) - 2 * (if u i ≠ v i then (1 : ℝ) else 0) := by
    intro i
    rw [RCLike.inner_apply, conj_trivial, bipolarEmbed_apply, bipolarEmbed_apply,
      mul_comm, bipolarCoord_mul_eq_ite]
    by_cases h : u i = v i
    · simp [h]
    · simp [h]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hcard :
      (∑ i : Fin d, if u i ≠ v i then (1 : ℝ) else 0) = (hammingDist u v : ℝ) := by
    rw [Finset.sum_boole]
    rfl
  rw [hcard]

/-- Inner product of bipolar embeddings expressed as the coordinate sum of
`bipolarCoord (u + v)`. -/
theorem inner_bipolarEmbed_eq_sum_bipolarCoord_add {d : ℕ} (u v : Hypervector d) :
    inner ℝ (bipolarEmbed u) (bipolarEmbed v) = ∑ i : Fin d, bipolarCoord ((u + v) i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, bipolarEmbed_apply, bipolarEmbed_apply,
    mul_comm, Pi.add_apply, bipolarCoord_add]

/-! ### 2. Exact Cosine Similarity Formula and Order Equivalence -/

/-- Exact affine relation between bipolar cosine similarity and Hamming distance for `0 < d`:
`bipolarCosSim u v = 1 - 2 * hammingDist u v / d` (`main.tex:350, 377, 396`). -/
theorem bipolarCosSim_eq_hammingDist {d : ℕ} (hd : 0 < d) (u v : Hypervector d) :
    bipolarCosSim u v = 1 - 2 * (hammingDist u v : ℝ) / (d : ℝ) := by
  rw [bipolarCosSim_eq_cos_angle, InnerProductGeometry.cos_angle, inner_bipolarEmbed,
    norm_bipolarEmbed, norm_bipolarEmbed, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [sub_div, div_self hd_ne]

/-- Average coordinate formula for bipolar cosine similarity:
`bipolarCosSim u v = (∑ i, bipolarCoord ((u + v) i)) / d`. -/
theorem bipolarCosSim_eq_sum_div {d : ℕ} (u v : Hypervector d) :
    bipolarCosSim u v = (∑ i : Fin d, bipolarCoord ((u + v) i)) / (d : ℝ) := by
  rw [bipolarCosSim_eq_cos_angle, InnerProductGeometry.cos_angle,
    inner_bipolarEmbed_eq_sum_bipolarCoord_add, norm_bipolarEmbed, norm_bipolarEmbed,
    Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-- Bipolar cosine similarity of a hypervector with itself is `1` (`0 < d`). -/
@[simp]
theorem bipolarCosSim_self {d : ℕ} (hd : 0 < d) (u : Hypervector d) :
    bipolarCosSim u u = 1 := by
  rw [bipolarCosSim_eq_hammingDist hd, hammingDist_self]
  simp

/-- Bipolar cosine similarity is symmetric. -/
theorem bipolarCosSim_comm {d : ℕ} (u v : Hypervector d) :
    bipolarCosSim u v = bipolarCosSim v u := by
  rw [bipolarCosSim_eq_cos_angle, bipolarCosSim_eq_cos_angle, InnerProductGeometry.angle_comm]

/-- Bipolar cosine similarity lies in `[-1, 1]` for all `0 < d`. -/
theorem bipolarCosSim_mem_Icc {d : ℕ} (hd : 0 < d) (u v : Hypervector d) :
    bipolarCosSim u v ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [bipolarCosSim_eq_hammingDist hd]
  have hle : (hammingDist u v : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (hammingDist_le_card_fintype (x := u) (y := v)).trans_eq (Fintype.card_fin d)
  have h0 : (0 : ℝ) ≤ (hammingDist u v : ℝ) := Nat.cast_nonneg _
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · have hdiv : 2 * (hammingDist u v : ℝ) / (d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hd_pos]
      linarith
    linarith
  · have hdiv : 0 ≤ 2 * (hammingDist u v : ℝ) / (d : ℝ) := by positivity
    linarith

/-- Binding (XOR) preserves bipolar cosine similarity (`0 < d`). -/
@[simp]
theorem bipolarCosSim_add_right {d : ℕ} (hd : 0 < d) (u v w : Hypervector d) :
    bipolarCosSim (u + w) (v + w) = bipolarCosSim u v := by
  rw [bipolarCosSim_eq_hammingDist hd, bipolarCosSim_eq_hammingDist hd, hammingDist_add_right]

/-- Bipolar cosine similarity is order-reversing in Hamming distance (`≤`, for `0 < d`). -/
theorem bipolarCosSim_le_iff_hammingDist_ge {d : ℕ} (hd : 0 < d)
    (u₁ v₁ u₂ v₂ : Hypervector d) :
    bipolarCosSim u₁ v₁ ≤ bipolarCosSim u₂ v₂ ↔
      hammingDist u₂ v₂ ≤ hammingDist u₁ v₁ := by
  rw [bipolarCosSim_eq_hammingDist hd, bipolarCosSim_eq_hammingDist hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro h
    have hdiv : 2 * (hammingDist u₂ v₂ : ℝ) / (d : ℝ) ≤ 2 * (hammingDist u₁ v₁ : ℝ) / (d : ℝ) := by
      linarith
    rw [div_le_div_iff_of_pos_right hd_pos] at hdiv
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    have hdiv : 2 * (hammingDist u₂ v₂ : ℝ) / (d : ℝ) ≤ 2 * (hammingDist u₁ v₁ : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff_of_pos_right hd_pos]
      linarith
    linarith

/-- Bipolar cosine similarity is strictly order-reversing in Hamming distance (`<`, for `0 < d`). -/
theorem bipolarCosSim_lt_iff_hammingDist_gt {d : ℕ} (hd : 0 < d)
    (u₁ v₁ u₂ v₂ : Hypervector d) :
    bipolarCosSim u₁ v₁ < bipolarCosSim u₂ v₂ ↔
      hammingDist u₂ v₂ < hammingDist u₁ v₁ := by
  rw [bipolarCosSim_eq_hammingDist hd, bipolarCosSim_eq_hammingDist hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro h
    have hdiv : 2 * (hammingDist u₂ v₂ : ℝ) / (d : ℝ) < 2 * (hammingDist u₁ v₁ : ℝ) / (d : ℝ) := by
      linarith
    rw [div_lt_div_iff_of_pos_right hd_pos] at hdiv
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    have hdiv : 2 * (hammingDist u₂ v₂ : ℝ) / (d : ℝ) < 2 * (hammingDist u₁ v₁ : ℝ) / (d : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hd_pos]
      linarith
    linarith

/-- Linear inverse Hamming similarity is order-reversing in Hamming distance (`≤`). -/
theorem invHammingSim_le_iff_hammingDist_ge {d : ℕ} (u₁ v₁ u₂ v₂ : Hypervector d) :
    invHammingSim u₁ v₁ ≤ invHammingSim u₂ v₂ ↔
      hammingDist u₂ v₂ ≤ hammingDist u₁ v₁ := by
  rw [invHammingSim_eq, invHammingSim_eq]
  constructor
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    linarith

/-- Linear inverse Hamming similarity is strictly order-reversing in Hamming distance (`<`). -/
theorem invHammingSim_lt_iff_hammingDist_gt {d : ℕ} (u₁ v₁ u₂ v₂ : Hypervector d) :
    invHammingSim u₁ v₁ < invHammingSim u₂ v₂ ↔
      hammingDist u₂ v₂ < hammingDist u₁ v₁ := by
  rw [invHammingSim_eq, invHammingSim_eq]
  constructor
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    linarith

/-- Reciprocal inverse Hamming similarity is order-reversing in Hamming distance (`≤`). -/
theorem recipHammingSim_le_iff_hammingDist_ge {d : ℕ} (u₁ v₁ u₂ v₂ : Hypervector d) :
    recipHammingSim u₁ v₁ ≤ recipHammingSim u₂ v₂ ↔
      hammingDist u₂ v₂ ≤ hammingDist u₁ v₁ := by
  rw [recipHammingSim_eq, recipHammingSim_eq]
  have h1 : (0 : ℝ) < 1 + (hammingDist u₁ v₁ : ℝ) := by positivity
  have h2 : (0 : ℝ) < 1 + (hammingDist u₂ v₂ : ℝ) := by positivity
  rw [inv_le_inv₀ h1 h2]
  constructor
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) ≤ (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    linarith

/-- Reciprocal inverse Hamming similarity is strictly order-reversing in Hamming distance (`<`). -/
theorem recipHammingSim_lt_iff_hammingDist_gt {d : ℕ} (u₁ v₁ u₂ v₂ : Hypervector d) :
    recipHammingSim u₁ v₁ < recipHammingSim u₂ v₂ ↔
      hammingDist u₂ v₂ < hammingDist u₁ v₁ := by
  rw [recipHammingSim_eq, recipHammingSim_eq]
  have h1 : (0 : ℝ) < 1 + (hammingDist u₁ v₁ : ℝ) := by positivity
  have h2 : (0 : ℝ) < 1 + (hammingDist u₂ v₂ : ℝ) := by positivity
  rw [inv_lt_inv₀ h1 h2]
  constructor
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (hammingDist u₂ v₂ : ℝ) < (hammingDist u₁ v₁ : ℝ) := by exact_mod_cast h
    linarith

/-! ### 3. Lipschitz Stability under Bit-Flip Memory Errors -/

/-- Hamming distance changes by at most `hammingDist u' u + hammingDist v' v` under bit-flip
perturbations of `u` and `v`. -/
theorem abs_hammingDist_sub_le {d : ℕ} (u u' v v' : Hypervector d) :
    |(hammingDist u' v' : ℝ) - (hammingDist u v : ℝ)| ≤
      (hammingDist u' u : ℝ) + (hammingDist v' v : ℝ) := by
  have h1 : hammingDist u' v' ≤ hammingDist u' u + hammingDist u v + hammingDist v' v := by
    calc
      hammingDist u' v' ≤ hammingDist u' u + hammingDist u v' := hammingDist_triangle u' u v'
      _ ≤ hammingDist u' u + (hammingDist u v + hammingDist v v') :=
        Nat.add_le_add_left (hammingDist_triangle u v v') _
      _ = hammingDist u' u + hammingDist u v + hammingDist v' v := by
        rw [hammingDist_comm v v']; omega
  have h2 : hammingDist u v ≤ hammingDist u' u + hammingDist u' v' + hammingDist v' v := by
    calc
      hammingDist u v ≤ hammingDist u u' + hammingDist u' v := hammingDist_triangle u u' v
      _ ≤ hammingDist u u' + (hammingDist u' v' + hammingDist v' v) :=
        Nat.add_le_add_left (hammingDist_triangle u' v' v) _
      _ = hammingDist u' u + hammingDist u' v' + hammingDist v' v := by
        rw [hammingDist_comm u u']; omega
  have h1r : (hammingDist u' v' : ℝ) ≤
      (hammingDist u' u : ℝ) + (hammingDist u v : ℝ) + (hammingDist v' v : ℝ) := by
    exact_mod_cast h1
  have h2r : (hammingDist u v : ℝ) ≤
      (hammingDist u' u : ℝ) + (hammingDist u' v' : ℝ) + (hammingDist v' v : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Bipolar cosine similarity changes by at most `2 * (b₁ + b₂) / d` under `b₁` bit flips in
`u` and `b₂` bit flips in `v` (`0 < d`, `main.tex:346, 476-481`). -/
theorem abs_bipolarCosSim_sub_le {d : ℕ} (hd : 0 < d) (u u' v v' : Hypervector d) :
    |bipolarCosSim u' v' - bipolarCosSim u v| ≤
      2 * ((hammingDist u' u : ℝ) + (hammingDist v' v : ℝ)) / (d : ℝ) := by
  rw [bipolarCosSim_eq_hammingDist hd, bipolarCosSim_eq_hammingDist hd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiff :
      (1 - 2 * (hammingDist u' v' : ℝ) / (d : ℝ)) - (1 - 2 * (hammingDist u v : ℝ) / (d : ℝ)) =
        -(2 / (d : ℝ)) * ((hammingDist u' v' : ℝ) - (hammingDist u v : ℝ)) := by
    ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (d : ℝ))]
  calc
    2 / (d : ℝ) * |(hammingDist u' v' : ℝ) - (hammingDist u v : ℝ)|
      ≤ 2 / (d : ℝ) * ((hammingDist u' u : ℝ) + (hammingDist v' v : ℝ)) := by
        gcongr
        exact abs_hammingDist_sub_le u u' v v'
    _ = 2 * ((hammingDist u' u : ℝ) + (hammingDist v' v : ℝ)) / (d : ℝ) := by ring

end Papers.arxiv_2205_07850
