module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Defs
public import Papers.arxiv_2206_05279.Defs

/-!
# Three-Way Auto-regressive (TWAR) Model and Parallel Decoding (`arXiv:2206.05279v1`)

Formalization of Section 3.1 (TWAR) and Appendix D of Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, and Shutao Xia, *PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework* (`arXiv:2206.05279v1`):

1. **Section 3.1 — Three-Way Auto-regressive (TWAR) Model
   (Equations –, `\Cref{fig:three-way}`,
   `\Cref{fig:ae_parallel}`)**:
   Channel-wise autoregressive prediction `twarPredict` on top/left-padded images, residual
   transform `twarResidual`, anti-diagonal parallel dependency for the red channel and
   column-parallel (row-independent) dependency for the green and blue channels during both
   prediction and decoding, parallel residual decoder `twarDecode`, exact lossless residual
   recovery `twarDecode_twarResidual` / `twarResidual_twarDecode` (`twarResidualEquiv`), finite
   image padding wrapper `twarPadImage`, and finite-window decoding locality `twarDecode_eq_of_le`.
2. **Appendix D (`\Cref{fig:receptive_field}`) — Receptive Field Causality Analysis**:
   Single-channel receptive-field stencils of sizes 3 through 7 proving why only the size-3
   TWAR stencil satisfies 1-pixel top-left anti-diagonal causality.

## Main declarations

- `Papers.arxiv_2206_05279.twarPredictR`, `Papers.arxiv_2206_05279.twarPredictG`,
  `Papers.arxiv_2206_05279.twarPredictB`, `Papers.arxiv_2206_05279.twarPredict`,
  `Papers.arxiv_2206_05279.twarResidual`, `Papers.arxiv_2206_05279.twarDecodeR`,
  `Papers.arxiv_2206_05279.twarDecodeG`, `Papers.arxiv_2206_05279.twarDecodeB`,
  `Papers.arxiv_2206_05279.twarDecode`, `Papers.arxiv_2206_05279.twarDecodeR_antidiag_step`,
  `Papers.arxiv_2206_05279.twarDecodeG_col_step`,
  `Papers.arxiv_2206_05279.twarDecodeB_col_step`,
  `Papers.arxiv_2206_05279.twarResidualEquiv`, `Papers.arxiv_2206_05279.twarPadImage`.
- `Papers.arxiv_2206_05279.twarReceptiveField3`, `Papers.arxiv_2206_05279.arReceptiveField4`,
  `Papers.arxiv_2206_05279.arReceptiveField5`, `Papers.arxiv_2206_05279.arReceptiveField6`,
  `Papers.arxiv_2206_05279.arReceptiveField7`,
  `Papers.arxiv_2206_05279.twarReceptiveField3_is_twar_causal`,
  `Papers.arxiv_2206_05279.arReceptiveField_ablation_not_twar_causal`.

## Source correspondence

In `arxiv.tex`:
- Section 3.1 (, Equations –
  , `\Cref{fig:three-way}`, `\Cref{fig:ae_parallel}`, lines 329–353):
  `twarPredictR`, `twarPredictG`, `twarPredictB`, `twarPredict`, `twarResidual`,
  `twarPredict_r_eq_of_lt_antidiag`, `twarPredict_g_eq_of_col`, `twarPredict_b_eq_of_col`,
  `twarDecodeR`, `twarDecodeG`, `twarDecodeB`, `twarDecode`, `twarDecodeR_eq_of_antidiag`,
  `twarDecodeR_antidiag_step`, `twarDecodeG_eq_of_row`, `twarDecodeG_col_step`,
  `twarDecodeB_eq_of_row`, `twarDecodeB_col_step`, `twarDecode_twarResidual`,
  `twarResidual_twarDecode`, `twarResidualEquiv`, `twarPadImage`.
- Appendix D (`\Cref{fig:receptive_field}`, lines 1288–1290): `twarReceptiveField3`,
  `arReceptiveField4`, `arReceptiveField5`, `arReceptiveField6`, `arReceptiveField7`,
  `twarReceptiveField3_is_twar_causal`, `arReceptiveField_ablation_not_twar_causal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_05279

/-! ## Section 3.1: Three-Way Auto-regressive (TWAR) Model and Parallel Decoding -/

section ThreeWayAutoregressive

variable {R : Type*} [Ring R]

/-- **Equation (2)**: TWAR red-channel prediction at interior pixel
$(u + 1, v + 1)$ of a top/left-padded image $x$ (where row $0$ and column $0$ store the top and
left padding):
$$\hat{x}_{r, u+1, v+1} = w_{r,1} x_{r, u, v} + w_{r,2} x_{r, u, v+1}
  + w_{r,3} x_{r, u+1, v} + b_r.$$ -/
def twarPredictR (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) : R :=
  params.wR1 * x .r u v + params.wR2 * x .r u (v + 1) +
    params.wR3 * x .r (u + 1) v + params.bR

/-- Definitional unfolding of `twarPredictR`. -/
lemma twarPredictR_def (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredictR params x u v =
      params.wR1 * x .r u v + params.wR2 * x .r u (v + 1) +
        params.wR3 * x .r (u + 1) v + params.bR := by
  unfold twarPredictR
  rfl

/-- **Equation (3)**: TWAR green-channel prediction at interior pixel
$(u + 1, v + 1)$ of a top/left-padded image $x$:
$$\hat{x}_{g, u+1, v+1} = w_{g,1} x_{g, u+1, v} + w_{g,2} x_{r, u+1, v}
  + w_{g,3} x_{r, u+1, v+1} + b_g.$$ -/
def twarPredictG (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) : R :=
  params.wG1 * x .g (u + 1) v + params.wG2 * x .r (u + 1) v +
    params.wG3 * x .r (u + 1) (v + 1) + params.bG

/-- Definitional unfolding of `twarPredictG`. -/
lemma twarPredictG_def (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredictG params x u v =
      params.wG1 * x .g (u + 1) v + params.wG2 * x .r (u + 1) v +
        params.wG3 * x .r (u + 1) (v + 1) + params.bG := by
  unfold twarPredictG
  rfl

/-- **Equation (4)**: TWAR blue-channel prediction at interior pixel
$(u + 1, v + 1)$ of a top/left-padded image $x$:
$$\hat{x}_{b, u+1, v+1} = w_{b,1} x_{b, u+1, v} + w_{b,2} x_{g, u+1, v}
  + w_{b,3} x_{g, u+1, v+1} + b_b.$$ -/
def twarPredictB (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) : R :=
  params.wB1 * x .b (u + 1) v + params.wB2 * x .g (u + 1) v +
    params.wB3 * x .g (u + 1) (v + 1) + params.bB

/-- Definitional unfolding of `twarPredictB`. -/
lemma twarPredictB_def (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredictB params x u v =
      params.wB1 * x .b (u + 1) v + params.wB2 * x .g (u + 1) v +
        params.wB3 * x .g (u + 1) (v + 1) + params.bB := by
  unfold twarPredictB
  rfl

/-- Unified Three-Way Auto-regressive prediction $\hat{x}_{c, u+1, v+1}$ across all channels
$c \in \{r, g, b\}$ (Section 3.1, Equations –). -/
def twarPredict (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) :
    RgbChannel → ℕ → ℕ → R
  | .r, u, v => twarPredictR params x u v
  | .g, u, v => twarPredictG params x u v
  | .b, u, v => twarPredictB params x u v

/-- Evaluation of `twarPredict` on the red channel `.r`. -/
@[simp, grind =]
lemma twarPredict_r (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredict params x .r u v = twarPredictR params x u v := by
  unfold twarPredict
  rfl

/-- Evaluation of `twarPredict` on the green channel `.g`. -/
@[simp, grind =]
lemma twarPredict_g (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredict params x .g u v = twarPredictG params x u v := by
  unfold twarPredict
  rfl

/-- Evaluation of `twarPredict` on the blue channel `.b`. -/
@[simp, grind =]
lemma twarPredict_b (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarPredict params x .b u v = twarPredictB params x u v := by
  unfold twarPredict
  rfl

/-- **Red-channel anti-diagonal parallel independence** (Section 3.1, `\Cref{fig:ae_parallel}`,
line 350): `twarPredict params x .r u v` at interior pixel $(u + 1, v + 1)$ depends only on
red-channel pixels $(u', v')$ lying on strictly earlier anti-diagonals
$u' + v' < (u + 1) + (v + 1)$. -/
theorem twarPredict_r_eq_of_lt_antidiag (params : TwarParams R)
    {x₁ x₂ : RgbChannel → ℕ → ℕ → R} {u v : ℕ}
    (h : ∀ u' v', u' + v' < (u + 1) + (v + 1) → x₁ .r u' v' = x₂ .r u' v') :
    twarPredict params x₁ .r u v = twarPredict params x₂ .r u v := by
  simp only [twarPredict_r, twarPredictR_def]
  rw [h u v (by omega), h u (v + 1) (by omega), h (u + 1) v (by omega)]

/-- **Green-channel column parallel independence** (Section 3.1, `\Cref{fig:ae_parallel}`,
line 351): `twarPredict params x .g u v` at interior pixel $(u + 1, v + 1)$ depends only on row
$u + 1$ of the red channel and column $v$ of row $u + 1$ of the green channel, so all rows $u$ in
green column $v + 1$ can be computed in parallel from column $v$. -/
theorem twarPredict_g_eq_of_col (params : TwarParams R)
    {x₁ x₂ : RgbChannel → ℕ → ℕ → R} {u v : ℕ}
    (hr_left : x₁ .r (u + 1) v = x₂ .r (u + 1) v)
    (hr_curr : x₁ .r (u + 1) (v + 1) = x₂ .r (u + 1) (v + 1))
    (hg_left : x₁ .g (u + 1) v = x₂ .g (u + 1) v) :
    twarPredict params x₁ .g u v = twarPredict params x₂ .g u v := by
  simp only [twarPredict_g, twarPredictG_def, hr_left, hr_curr, hg_left]

/-- **Blue-channel column parallel independence** (Section 3.1, `\Cref{fig:ae_parallel}`,
line 351): `twarPredict params x .b u v` at interior pixel $(u + 1, v + 1)$ depends only on row
$u + 1$ of the green channel and column $v$ of row $u + 1$ of the blue channel, so all rows $u$ in
blue column $v + 1$ can be computed in parallel from column $v$. -/
theorem twarPredict_b_eq_of_col (params : TwarParams R)
    {x₁ x₂ : RgbChannel → ℕ → ℕ → R} {u v : ℕ}
    (hg_left : x₁ .g (u + 1) v = x₂ .g (u + 1) v)
    (hg_curr : x₁ .g (u + 1) (v + 1) = x₂ .g (u + 1) (v + 1))
    (hb_left : x₁ .b (u + 1) v = x₂ .b (u + 1) v) :
    twarPredict params x₁ .b u v = twarPredict params x₂ .b u v := by
  simp only [twarPredict_b, twarPredictB_def, hg_left, hg_curr, hb_left]

/-- TWAR residual transform $r = x - \hat{x}$ on a top/left-padded image $x$ (Section 3.1,
line 329): preserves the fixed top padding at row $0$ and left padding at column $0$, and stores
$x_{c, u+1, v+1} - \hat{x}_{c, u+1, v+1}$ at every interior pixel $(u + 1, v + 1)$. -/
def twarResidual (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (c : RgbChannel) : ℕ → ℕ → R
  | 0, v => x c 0 v
  | u + 1, 0 => x c (u + 1) 0
  | u + 1, v + 1 => x c (u + 1) (v + 1) - twarPredict params x c u v

/-- Top-row boundary condition of `twarResidual`. -/
@[simp, grind =]
lemma twarResidual_zero_left (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (c : RgbChannel) (v : ℕ) :
    twarResidual params x c 0 v = x c 0 v := by
  unfold twarResidual
  rfl

/-- Left-column boundary condition of `twarResidual`. -/
@[simp, grind =]
lemma twarResidual_zero_right (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (c : RgbChannel) (u : ℕ) :
    twarResidual params x c (u + 1) 0 = x c (u + 1) 0 := by
  unfold twarResidual
  rfl

/-- Interior pixel formula $r_{c, u+1, v+1} = x_{c, u+1, v+1} - \hat{x}_{c, u+1, v+1}$ for
`twarResidual`. -/
@[simp, grind =]
lemma twarResidual_succ_succ (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (c : RgbChannel) (u v : ℕ) :
    twarResidual params x c (u + 1) (v + 1) = x c (u + 1) (v + 1) - twarPredict params x c u v := by
  unfold twarResidual
  rfl

/-- Anti-diagonal parallel decoder for the red channel (Section 3.1, `\Cref{fig:ae_parallel}`),
recursing solely along the anti-diagonal index $u + v$. -/
def twarDecodeR (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, v => r .r 0 v
  | u + 1, 0 => r .r (u + 1) 0
  | u + 1, v + 1 =>
      r .r (u + 1) (v + 1) +
        (params.wR1 * twarDecodeR params r u v +
          params.wR2 * twarDecodeR params r u (v + 1) +
          params.wR3 * twarDecodeR params r (u + 1) v + params.bR)
termination_by u v => u + v

/-- Top-row boundary condition of `twarDecodeR`. -/
@[simp, grind =]
lemma twarDecodeR_zero_left (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) (v : ℕ) :
    twarDecodeR params r 0 v = r .r 0 v := by
  rw [twarDecodeR]

/-- Left-column boundary condition of `twarDecodeR`. -/
@[simp, grind =]
lemma twarDecodeR_zero_right (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) (u : ℕ) :
    twarDecodeR params r (u + 1) 0 = r .r (u + 1) 0 := by
  rw [twarDecodeR]

/-- Interior anti-diagonal step of `twarDecodeR`. -/
@[simp, grind =]
lemma twarDecodeR_succ_succ (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) (u v : ℕ) :
    twarDecodeR params r (u + 1) (v + 1) =
      r .r (u + 1) (v + 1) +
        (params.wR1 * twarDecodeR params r u v +
          params.wR2 * twarDecodeR params r u (v + 1) +
          params.wR3 * twarDecodeR params r (u + 1) v + params.bR) := by
  rw [twarDecodeR]

/-- Column-parallel decoder for the green channel given the recovered red channel `xR`
(Section 3.1, `\Cref{fig:ae_parallel}`), recursing solely along the column index $v$. -/
def twarDecodeG (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xR : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, v => r .g 0 v
  | u + 1, 0 => r .g (u + 1) 0
  | u + 1, v + 1 =>
      r .g (u + 1) (v + 1) +
        (params.wG1 * twarDecodeG params r xR (u + 1) v +
          params.wG2 * xR (u + 1) v +
          params.wG3 * xR (u + 1) (v + 1) + params.bG)
termination_by _ v => v

/-- Top-row boundary condition of `twarDecodeG`. -/
@[simp, grind =]
lemma twarDecodeG_zero_left (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xR : ℕ → ℕ → R) (v : ℕ) :
    twarDecodeG params r xR 0 v = r .g 0 v := by
  rw [twarDecodeG]

/-- Left-column boundary condition of `twarDecodeG`. -/
@[simp, grind =]
lemma twarDecodeG_zero_right (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xR : ℕ → ℕ → R) (u : ℕ) :
    twarDecodeG params r xR (u + 1) 0 = r .g (u + 1) 0 := by
  rw [twarDecodeG]

/-- Interior column-parallel step of `twarDecodeG`. -/
@[simp, grind =]
lemma twarDecodeG_succ_succ (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xR : ℕ → ℕ → R) (u v : ℕ) :
    twarDecodeG params r xR (u + 1) (v + 1) =
      r .g (u + 1) (v + 1) +
        (params.wG1 * twarDecodeG params r xR (u + 1) v +
          params.wG2 * xR (u + 1) v +
          params.wG3 * xR (u + 1) (v + 1) + params.bG) := by
  rw [twarDecodeG]

/-- Column-parallel decoder for the blue channel given the recovered green channel `xG`
(Section 3.1, `\Cref{fig:ae_parallel}`), recursing solely along the column index $v$. -/
def twarDecodeB (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xG : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0, v => r .b 0 v
  | u + 1, 0 => r .b (u + 1) 0
  | u + 1, v + 1 =>
      r .b (u + 1) (v + 1) +
        (params.wB1 * twarDecodeB params r xG (u + 1) v +
          params.wB2 * xG (u + 1) v +
          params.wB3 * xG (u + 1) (v + 1) + params.bB)
termination_by _ v => v

/-- Top-row boundary condition of `twarDecodeB`. -/
@[simp, grind =]
lemma twarDecodeB_zero_left (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xG : ℕ → ℕ → R) (v : ℕ) :
    twarDecodeB params r xG 0 v = r .b 0 v := by
  rw [twarDecodeB]

/-- Left-column boundary condition of `twarDecodeB`. -/
@[simp, grind =]
lemma twarDecodeB_zero_right (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xG : ℕ → ℕ → R) (u : ℕ) :
    twarDecodeB params r xG (u + 1) 0 = r .b (u + 1) 0 := by
  rw [twarDecodeB]

/-- Interior column-parallel step of `twarDecodeB`. -/
@[simp, grind =]
lemma twarDecodeB_succ_succ (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R)
    (xG : ℕ → ℕ → R) (u v : ℕ) :
    twarDecodeB params r xG (u + 1) (v + 1) =
      r .b (u + 1) (v + 1) +
        (params.wB1 * twarDecodeB params r xG (u + 1) v +
          params.wB2 * xG (u + 1) v +
          params.wB3 * xG (u + 1) (v + 1) + params.bB) := by
  rw [twarDecodeB]

/-- Three-stage parallel TWAR decoder recovering the original padded RGB image $x$ from its
residual $r$ (Section 3.1, lines 350–353): first recovering the red channel anti-diagonal by
anti-diagonal (`twarDecodeR`), then the green channel column by column (`twarDecodeG`), and finally
the blue channel column by column (`twarDecodeB`). -/
def twarDecode (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    RgbChannel → ℕ → ℕ → R
  | .r => twarDecodeR params r
  | .g => twarDecodeG params r (twarDecodeR params r)
  | .b => twarDecodeB params r (twarDecodeG params r (twarDecodeR params r))

/-- Red-channel component of `twarDecode`. -/
@[simp, grind =]
lemma twarDecode_r (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    twarDecode params r .r = twarDecodeR params r := by
  unfold twarDecode
  rfl

/-- Green-channel component of `twarDecode`. -/
@[simp, grind =]
lemma twarDecode_g (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    twarDecode params r .g = twarDecodeG params r (twarDecodeR params r) := by
  unfold twarDecode
  rfl

/-- Blue-channel component of `twarDecode`. -/
@[simp, grind =]
lemma twarDecode_b (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    twarDecode params r .b =
      twarDecodeB params r (twarDecodeG params r (twarDecodeR params r)) := by
  unfold twarDecode
  rfl

/-- Anti-diagonal recovery of the red channel from `twarResidual params x`. -/
theorem twarDecodeR_twarResidual (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (u v : ℕ) :
    twarDecodeR params (twarResidual params x) u v = x .r u v := by
  induction h : u + v using Nat.strongRecOn generalizing u v with
  | ind d ih =>
    rcases u with _ | u
    · simp
    · rcases v with _ | v
      · simp
      · rw [twarDecodeR_succ_succ, twarResidual_succ_succ, twarPredict_r, twarPredictR_def,
          ih (u + v) (by omega) u v rfl,
          ih (u + (v + 1)) (by omega) u (v + 1) rfl,
          ih (u + 1 + v) (by omega) (u + 1) v rfl]
        exact sub_add_cancel _ _

/-- Column-by-column recovery of the green channel from `twarResidual params x` once the red
channel `x .r` is decoded. -/
theorem twarDecodeG_twarResidual (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (u v : ℕ) :
    twarDecodeG params (twarResidual params x) (x .r) u v = x .g u v := by
  induction v generalizing u with
  | zero =>
    rcases u with _ | u <;> simp
  | succ v ih =>
    rcases u with _ | u
    · simp
    · rw [twarDecodeG_succ_succ, twarResidual_succ_succ, twarPredict_g, twarPredictG_def,
        ih (u + 1)]
      exact sub_add_cancel _ _

/-- Column-by-column recovery of the blue channel from `twarResidual params x` once the green
channel `x .g` is decoded. -/
theorem twarDecodeB_twarResidual (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R)
    (u v : ℕ) :
    twarDecodeB params (twarResidual params x) (x .g) u v = x .b u v := by
  induction v generalizing u with
  | zero =>
    rcases u with _ | u <;> simp
  | succ v ih =>
    rcases u with _ | u
    · simp
    · rw [twarDecodeB_succ_succ, twarResidual_succ_succ, twarPredict_b, twarPredictB_def,
        ih (u + 1)]
      exact sub_add_cancel _ _

/-- **Exact lossless image recovery from TWAR residual** (Section 3.1, line 352):
`twarDecode params (twarResidual params x) = x`. -/
@[simp, grind =]
theorem twarDecode_twarResidual (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) :
    twarDecode params (twarResidual params x) = x := by
  ext c u v
  have hR : twarDecodeR params (twarResidual params x) = x .r := by
    ext u' v'; exact twarDecodeR_twarResidual params x u' v'
  have hG : twarDecodeG params (twarResidual params x) (x .r) = x .g := by
    ext u' v'; exact twarDecodeG_twarResidual params x u' v'
  cases c
  · exact twarDecodeR_twarResidual params x u v
  · simp [hR, twarDecodeG_twarResidual]
  · simp [hR, hG, twarDecodeB_twarResidual]

/-- Taking the TWAR residual of a decoded residual image reproduces the original residual `r`. -/
@[simp, grind =]
theorem twarResidual_twarDecode (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    twarResidual params (twarDecode params r) = r := by
  ext c u v
  rcases u with _ | u
  · cases c <;> simp
  · rcases v with _ | v
    · cases c <;> simp
    · cases c <;>
        simp [twarPredictR_def, twarPredictG_def, twarPredictB_def]

/-- The TWAR residual transform and parallel TWAR decoder form a lossless bijection on top/left-
padded RGB images (Section 3.1, lines 329–353). -/
def twarResidualEquiv (params : TwarParams R) :
    (RgbChannel → ℕ → ℕ → R) ≃ (RgbChannel → ℕ → ℕ → R) where
  toFun := twarResidual params
  invFun := twarDecode params
  left_inv := twarDecode_twarResidual params
  right_inv := twarResidual_twarDecode params

/-- Applying `twarResidualEquiv params` computes `twarResidual params`. -/
@[simp, grind =]
lemma twarResidualEquiv_apply (params : TwarParams R) (x : RgbChannel → ℕ → ℕ → R) :
    twarResidualEquiv params x = twarResidual params x := by
  unfold twarResidualEquiv
  rfl

/-- Applying `(twarResidualEquiv params).symm` computes `twarDecode params`. -/
@[simp, grind =]
lemma twarResidualEquiv_symm_apply (params : TwarParams R) (r : RgbChannel → ℕ → ℕ → R) :
    (twarResidualEquiv params).symm r = twarDecode params r := by
  unfold twarResidualEquiv
  rfl

/-- **Red-channel parallel decoding anti-diagonal dependency** (Section 3.1,
`\Cref{fig:ae_parallel}`, line 350): the decoded red-channel pixel `twarDecodeR params r u v`
depends only on red-channel residuals `r .r u' v'` with $u' + v' \le u + v$. -/
theorem twarDecodeR_eq_of_antidiag (params : TwarParams R)
    {r₁ r₂ : RgbChannel → ℕ → ℕ → R} {u v : ℕ}
    (h : ∀ u' v', u' + v' ≤ u + v → r₁ .r u' v' = r₂ .r u' v') :
    twarDecodeR params r₁ u v = twarDecodeR params r₂ u v := by
  suffices ∀ d u v, u + v = d →
      (∀ u' v', u' + v' ≤ u + v → r₁ .r u' v' = r₂ .r u' v') →
      twarDecodeR params r₁ u v = twarDecodeR params r₂ u v from
    this (u + v) u v rfl h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v hd h
    subst hd
    rcases u with _ | u
    · simp [h 0 v (by omega)]
    · rcases v with _ | v
      · simp [h (u + 1) 0 (by omega)]
      · rw [twarDecodeR_succ_succ, twarDecodeR_succ_succ, h (u + 1) (v + 1) (by omega),
          ih (u + v) (by omega) u v rfl (fun u' v' hle ↦ h u' v' (by omega)),
          ih (u + (v + 1)) (by omega) u (v + 1) rfl (fun u' v' hle ↦ h u' v' (by omega)),
          ih (u + 1 + v) (by omega) (u + 1) v rfl (fun u' v' hle ↦ h u' v' (by omega))]

/-- **One-step anti-diagonal parallel red-channel decoding update** (Section 3.1,
`\Cref{fig:ae_parallel}`): once all red-channel pixels on strictly earlier anti-diagonals
$u' + v' < (u + 1) + (v + 1)$ are decoded into `xR`, every interior pixel $(u + 1, v + 1)$ on
anti-diagonal $(u + 1) + (v + 1)$ is decoded independently in a single parallel step. -/
theorem twarDecodeR_antidiag_step (params : TwarParams R)
    (r : RgbChannel → ℕ → ℕ → R) (xR : ℕ → ℕ → R) {u v : ℕ}
    (hprev : ∀ u' v', u' + v' < (u + 1) + (v + 1) →
      twarDecodeR params r u' v' = xR u' v') :
    twarDecodeR params r (u + 1) (v + 1) =
      r .r (u + 1) (v + 1) +
        (params.wR1 * xR u v + params.wR2 * xR u (v + 1) +
          params.wR3 * xR (u + 1) v + params.bR) := by
  rw [twarDecodeR_succ_succ, hprev u v (by omega), hprev u (v + 1) (by omega),
    hprev (u + 1) v (by omega)]

/-- **Green-channel row-independence during column-parallel decoding** (Section 3.1,
`\Cref{fig:ae_parallel}`, line 351): `twarDecodeG params r xR u v` depends solely on row $u$
(`r .g u v'` and `xR u v'` for $v' \le v$), so all rows $u$ in column $v$ can be decoded
simultaneously in parallel without cross-row dependencies. -/
theorem twarDecodeG_eq_of_row (params : TwarParams R)
    {r₁ r₂ : RgbChannel → ℕ → ℕ → R} {xR₁ xR₂ : ℕ → ℕ → R} {u v : ℕ}
    (hr : ∀ v' ≤ v, r₁ .g u v' = r₂ .g u v')
    (hxR : ∀ v' ≤ v, xR₁ u v' = xR₂ u v') :
    twarDecodeG params r₁ xR₁ u v = twarDecodeG params r₂ xR₂ u v := by
  induction v with
  | zero =>
    rcases u with _ | u <;> simp [hr 0 (le_refl 0)]
  | succ v ih =>
    rcases u with _ | u
    · simp [hr (v + 1) (le_refl _)]
    · rw [twarDecodeG_succ_succ, twarDecodeG_succ_succ, hr (v + 1) (le_refl _),
        ih (fun v' hv' ↦ hr v' (by omega)) (fun v' hv' ↦ hxR v' (by omega)),
        hxR v (by omega), hxR (v + 1) (le_refl _)]

/-- **One-step column-parallel green-channel decoding update** (Section 3.1,
`\Cref{fig:ae_parallel}`): once the red channel `xR` and column $v$ of the green channel `xGCol`
are available, every interior row $u + 1$ in green column $v + 1$ is updated independently. -/
theorem twarDecodeG_col_step (params : TwarParams R)
    (r : RgbChannel → ℕ → ℕ → R) (xR : ℕ → ℕ → R) (xGCol : ℕ → R) {u v : ℕ}
    (hprev : twarDecodeG params r xR (u + 1) v = xGCol (u + 1)) :
    twarDecodeG params r xR (u + 1) (v + 1) =
      r .g (u + 1) (v + 1) +
        (params.wG1 * xGCol (u + 1) + params.wG2 * xR (u + 1) v +
          params.wG3 * xR (u + 1) (v + 1) + params.bG) := by
  rw [twarDecodeG_succ_succ, hprev]

/-- **Blue-channel row-independence during column-parallel decoding** (Section 3.1,
`\Cref{fig:ae_parallel}`, line 351): `twarDecodeB params r xG u v` depends solely on row $u$
(`r .b u v'` and `xG u v'` for $v' \le v$), so all rows $u$ in column $v$ can be decoded
simultaneously in parallel without cross-row dependencies. -/
theorem twarDecodeB_eq_of_row (params : TwarParams R)
    {r₁ r₂ : RgbChannel → ℕ → ℕ → R} {xG₁ xG₂ : ℕ → ℕ → R} {u v : ℕ}
    (hr : ∀ v' ≤ v, r₁ .b u v' = r₂ .b u v')
    (hxG : ∀ v' ≤ v, xG₁ u v' = xG₂ u v') :
    twarDecodeB params r₁ xG₁ u v = twarDecodeB params r₂ xG₂ u v := by
  induction v with
  | zero =>
    rcases u with _ | u <;> simp [hr 0 (le_refl 0)]
  | succ v ih =>
    rcases u with _ | u
    · simp [hr (v + 1) (le_refl _)]
    · rw [twarDecodeB_succ_succ, twarDecodeB_succ_succ, hr (v + 1) (le_refl _),
        ih (fun v' hv' ↦ hr v' (by omega)) (fun v' hv' ↦ hxG v' (by omega)),
        hxG v (by omega), hxG (v + 1) (le_refl _)]

/-- **One-step column-parallel blue-channel decoding update** (Section 3.1,
`\Cref{fig:ae_parallel}`): once the green channel `xG` and column $v$ of the blue channel `xBCol`
are available, every interior row $u + 1$ in blue column $v + 1$ is updated independently. -/
theorem twarDecodeB_col_step (params : TwarParams R)
    (r : RgbChannel → ℕ → ℕ → R) (xG : ℕ → ℕ → R) (xBCol : ℕ → R) {u v : ℕ}
    (hprev : twarDecodeB params r xG (u + 1) v = xBCol (u + 1)) :
    twarDecodeB params r xG (u + 1) (v + 1) =
      r .b (u + 1) (v + 1) +
        (params.wB1 * xBCol (u + 1) + params.wB2 * xG (u + 1) v +
          params.wB3 * xG (u + 1) (v + 1) + params.bB) := by
  rw [twarDecodeB_succ_succ, hprev]

/-- **Finite-window locality of TWAR decoding**: decoding at `(c, u, v)` depends only on
residuals at coordinates `(c', u', v')` with $u' \le u$ and $v' \le v$. -/
theorem twarDecode_eq_of_le (params : TwarParams R)
    {r₁ r₂ : RgbChannel → ℕ → ℕ → R} {u v : ℕ}
    (h : ∀ c u' v', u' ≤ u → v' ≤ v → r₁ c u' v' = r₂ c u' v') (c : RgbChannel) :
    twarDecode params r₁ c u v = twarDecode params r₂ c u v := by
  have hR : ∀ u' v', u' ≤ u → v' ≤ v →
      twarDecodeR params r₁ u' v' = twarDecodeR params r₂ u' v' := by
    intro u' v' hu' hv'
    revert hu' hv'
    induction d : u' + v' using Nat.strongRecOn generalizing u' v' with
    | ind d ih =>
      intro hu' hv'
      rcases u' with _ | u'
      · simp [h .r 0 v' hu' hv']
      · rcases v' with _ | v'
        · simp [h .r (u' + 1) 0 hu' hv']
        · rw [twarDecodeR_succ_succ, twarDecodeR_succ_succ, h .r (u' + 1) (v' + 1) hu' hv',
            ih (u' + v') (by omega) u' v' rfl (by omega) (by omega),
            ih (u' + (v' + 1)) (by omega) u' (v' + 1) rfl (by omega) hv',
            ih (u' + 1 + v') (by omega) (u' + 1) v' rfl hu' (by omega)]
  have hG : ∀ u' ≤ u, ∀ v' ≤ v,
      twarDecodeG params r₁ (twarDecodeR params r₁) u' v' =
        twarDecodeG params r₂ (twarDecodeR params r₂) u' v' := by
    intro u' hu' v' hv'
    exact twarDecodeG_eq_of_row params
      (fun b hb ↦ h .g u' b hu' (by omega))
      (fun b hb ↦ hR u' b hu' (by omega))
  cases c
  · exact hR u v (le_refl u) (le_refl v)
  · exact hG u (le_refl u) v (le_refl v)
  · exact twarDecodeB_eq_of_row params
      (fun b hb ↦ h .b u b (le_refl u) hb)
      (fun b hb ↦ hG u (le_refl u) b hb)

/-- Top-and-left padding of a finite `H × W` RGB image `img : RgbChannel → Fin H → Fin W → R`
with fixed top row `padTop` and left column `padLeft` (Section 3.1, line 344). -/
def twarPadImage (H W : ℕ) (padTop : RgbChannel → ℕ → R) (padLeft : RgbChannel → ℕ → R)
    (img : RgbChannel → Fin H → Fin W → R) (c : RgbChannel) : ℕ → ℕ → R
  | 0, v => padTop c v
  | u + 1, 0 => padLeft c u
  | u + 1, v + 1 =>
      if hu : u < H then
        if hv : v < W then img c ⟨u, hu⟩ ⟨v, hv⟩ else 0
      else 0

/-- Decoding the TWAR residual of a top/left-padded finite `H × W` image recovers `img` at every
interior pixel `(u + 1, v + 1)`. -/
theorem twarDecode_twarResidual_padImage (params : TwarParams R) (H W : ℕ)
    (padTop : RgbChannel → ℕ → R) (padLeft : RgbChannel → ℕ → R)
    (img : RgbChannel → Fin H → Fin W → R) (c : RgbChannel) (u : Fin H) (v : Fin W) :
    twarDecode params (twarResidual params (twarPadImage H W padTop padLeft img))
      c (u.val + 1) (v.val + 1) = img c u v := by
  rw [twarDecode_twarResidual]
  simp [twarPadImage, u.isLt, v.isLt]

/-! ### Appendix D: Receptive Field Rules of the AR Model (`\Cref{fig:receptive_field}`) -/

/-- The size-3 relative-offset stencil $\{(-1,-1), (-1,0), (0,-1)\}$ of the TWAR red channel
(Figure 1b  and Table 3 ). -/
def twarReceptiveField3 : Finset (ℤ × ℤ) :=
  {(-1, -1), (-1, 0), (0, -1)}

/-- The size-4 relative-offset stencil $\{(-1,-1), (-1,0), (-1,1), (0,-1)\}$ from Appendix D,
Figure 6 (`\Cref{fig:receptive_field}`, panel "4"). -/
def arReceptiveField4 : Finset (ℤ × ℤ) :=
  {(-1, -1), (-1, 0), (-1, 1), (0, -1)}

/-- The size-5 relative-offset stencil $\{(-2,1), (-2,2), (-1,-1), (-1,0), (0,-1)\}$ from
Appendix D, Figure 6 (`\Cref{fig:receptive_field}`, panel "5"). -/
def arReceptiveField5 : Finset (ℤ × ℤ) :=
  {(-2, 1), (-2, 2), (-1, -1), (-1, 0), (0, -1)}

/-- The size-6 relative-offset stencil
$\{(-2,1), (-2,2), (-1,-1), (-1,0), (-1,1), (0,-1)\}$ from Appendix D, Figure 6
(`\Cref{fig:receptive_field}`, panel "6"). -/
def arReceptiveField6 : Finset (ℤ × ℤ) :=
  {(-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (0, -1)}

/-- The size-7 relative-offset stencil
$\{(-2,0), (-2,1), (-2,2), (-1,-1), (-1,0), (-1,1), (0,-1)\}$ from Appendix D, Figure 6
(`\Cref{fig:receptive_field}`, panel "7"). -/
def arReceptiveField7 : Finset (ℤ × ℤ) :=
  {(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (0, -1)}

/-- `twarReceptiveField3` has cardinality $3$. -/
@[simp, grind =]
theorem card_twarReceptiveField3 : twarReceptiveField3.card = 3 := by decide

/-- `arReceptiveField4` has cardinality $4$. -/
@[simp, grind =]
theorem card_arReceptiveField4 : arReceptiveField4.card = 4 := by decide

/-- `arReceptiveField5` has cardinality $5$. -/
@[simp, grind =]
theorem card_arReceptiveField5 : arReceptiveField5.card = 5 := by decide

/-- `arReceptiveField6` has cardinality $6$. -/
@[simp, grind =]
theorem card_arReceptiveField6 : arReceptiveField6.card = 6 := by decide

/-- `arReceptiveField7` has cardinality $7$. -/
@[simp, grind =]
theorem card_arReceptiveField7 : arReceptiveField7.card = 7 := by decide

/-- Every offset $(du, dv)$ in the size-3 TWAR receptive field satisfies $du + dv < 0$ (strictly
earlier anti-diagonal) and $du \le 0 \land dv \le 0$ (top-left causal quadrant), enabling single-
row/single-column padding and anti-diagonal parallel decoding. -/
theorem twarReceptiveField3_antidiag_neg :
    ∀ p ∈ twarReceptiveField3, p.1 + p.2 < 0 ∧ p.1 ≤ 0 ∧ p.2 ≤ 0 := by decide

/-- Every offset $(du, dv)$ in the size-3 TWAR receptive field lies in the single-step top-left
anti-diagonal window $du + dv < 0 \land -1 \le du \le 0 \land -1 \le dv \le 0$ (Appendix D,
Figure 6 `\Cref{fig:receptive_field}` and Table 3 ). -/
theorem twarReceptiveField3_is_twar_causal :
    ∀ p ∈ twarReceptiveField3,
      p.1 + p.2 < 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0 := by decide

/-- Every ablation receptive field of size $4, 5, 6, 7$ in Figure 6 (`\Cref{fig:receptive_field}`)
contains an offset $(du, dv)$ with $du + dv = 0$ (specifically $(-1, 1)$ or $(-2, 2)$, lying on
the *same* anti-diagonal as the target pixel), preventing anti-diagonal parallel decoding
(Appendix D, line 1289). -/
theorem arReceptiveField_ablation_has_same_antidiag :
    ∀ S ∈ [arReceptiveField4, arReceptiveField5, arReceptiveField6, arReceptiveField7],
      ∃ p ∈ S, p.1 + p.2 = 0 := by decide

/-- Every ablation receptive field of size $4, 5, 6, 7$ in Figure 6 (`\Cref{fig:receptive_field}`)
contains a positive-column offset $dv > 0$ looking ahead to column $v + 1$ or $v + 2$, whereas the
size-3 TWAR stencil stays strictly inside $dv \le 0$. -/
theorem arReceptiveField_ablation_has_pos_col :
    ∀ S ∈ [arReceptiveField4, arReceptiveField5, arReceptiveField6, arReceptiveField7],
      ∃ p ∈ S, 0 < p.2 := by decide

/-- None of the larger ablation stencils of sizes 4, 5, 6, 7 in Figure 6
(`\Cref{fig:receptive_field}`) satisfies the single-step top-left anti-diagonal condition
$du + dv < 0 \land -1 \le du \le 0 \land -1 \le dv \le 0$ (each includes an offset on the same
anti-diagonal $du + dv = 0$ as well as $dv > 0$). -/
theorem arReceptiveField_ablation_not_twar_causal :
    ∀ S ∈ [arReceptiveField4, arReceptiveField5, arReceptiveField6, arReceptiveField7],
      ¬ (∀ p ∈ S, p.1 + p.2 < 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 0) := by
  decide

end ThreeWayAutoregressive

end Papers.arxiv_2206_05279

end
