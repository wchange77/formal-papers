module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Jalilian, A. Abdi, G. Hojjati, "Variable
   stepsize SDIMSIMs for ordinary differential equations", arXiv:2105.05668,
   https://arxiv.org/abs/2105.05668. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05668.OrderConditions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Variable-Stepsize SDIMSIM of Order $p = 4$

Construction and algebraic verification of the explicit variable-stepsize second derivative
diagonally implicit multistage integration method (VS SDIMSIM) of order $p = 4$ and stage order
$q = 4$ from Subsection 3.4 (``, `main.tex:910-1681`) of Jalilian, Abdi, and
Hojjati (`arXiv:2105.05668`), under standard Lean axioms.

## Main declarations

- `vsSdimsimOrderFourWeight`, `vsSdimsimOrderFour`: explicit four-stage, four-value VS SDIMSIM
  of order $p = 4$ and stage order $q = 4$ on $\rho = 3$ past stepsize ratios (`main.tex:913,
  935-1681`), with rank-one weight vector $v_4 = [1/2, 1/4, 8/25, -7/100]^T$ and the sign-corrected
  $-\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ term in $b_{11}(\sigma_n)$.
- `vsSdimsimOrderFour_isExplicit`, `vsSdimsimOrderFour_hasRankOneV`,
  `vsSdimsimOrderFour_satisfiesOrderConditions`, `vsSdimsimOrderFour_principalErrorConst`:
  proofs that `vsSdimsimOrderFour` is explicit, has rank-one propagation matrix $V(\sigma) =
  e v_4^T$ with $v_4^T e = 1$, satisfies the order-4 matrix conditions `\eqref{OC.Matrix}` whenever
  $\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,3}, \sigma_{n,1} + \sigma_{n,2}, \sigma_{n,2} +
  \sigma_{n,3}, \sigma_{n,1} + \sigma_{n,2} + \sigma_{n,3} \ne 0$, and attains constant-stepsize
  principal error constant $\mathcal{C}_4 = 3791 / 1620000 \approx 2.34 \times 10^{-3}$.
- `vsSdimsimOrderFourLiteral`, `vsSdimsimOrderFourLiteral_not_satisfiesOrderConditions`:
  sign-flipped addition reading (`+\frac{77}{200}\sigma_{n,2}\sigma_{n,3}`) of `main.tex:1134-1137`
  for $b_{11}(\sigma_n)$ and proof that it fails `\eqref{OC.Matrix}` at $\sigma = [1, 1, 1]^T$.
- `vsSdimsimOrderFourJuxt`, `vsSdimsimOrderFourJuxt_not_satisfiesOrderConditions`:
  literal-juxtaposition reading (`(\frac{9}{4}\sigma_{n,1}\sigma_{n,2}^2)(\frac{77}{200}\sigma_{n,2}
  \sigma_{n,3})`) of `main.tex:1134-1137` and proof that it fails `\eqref{OC.Matrix}` at
  $\sigma = [1, 1, 1]^T$.

## Source correspondence

- `main.tex` (``, `main.tex:910-1681`,
  `arXiv:2105.05668`): `vsSdimsimOrderFourWeight`, `vsSdimsimOrderFour`,
  `vsSdimsimOrderFour_isExplicit`, `vsSdimsimOrderFour_hasRankOneV`,
  `vsSdimsimOrderFour_satisfiesOrderConditions`, `vsSdimsimOrderFour_principalErrorConst`,
  `vsSdimsimOrderFourLiteral`, `vsSdimsimOrderFourLiteral_not_satisfiesOrderConditions`,
  `vsSdimsimOrderFourJuxt`, `vsSdimsimOrderFourJuxt_not_satisfiesOrderConditions`.

## Formalization notes

- `main.tex:1134-1137`: In $b_{11}(\sigma_n)$ (`Subsec.3.4`), `main.tex` prints
  `+\frac94\,\sigma_{n,1}{\sigma_{n,2}}^{2}{\frac{77}{200}}\,\sigma_{n,2}\sigma_{n,3}`, omitting
  the minus sign present in $b_{21}$, $b_{31}$, and $b_{41}$ (`main.tex:1275, 1411, 1545`). Both
  literal readings violate first-order consistency at $\sigma = [1, 1, 1]^T$ in entry $(0, 1)$ of
  `\eqref{OC.Matrix}`: the sign-flipped addition reading gives $1 \ne 177/100$
  (`vsSdimsimOrderFourLiteral_not_satisfiesOrderConditions`), and the literal juxtaposition
  multiplication reading gives $1 \ne 1/800$
  (`vsSdimsimOrderFourJuxt_not_satisfiesOrderConditions`). Restoring $-\frac{77}{200}\sigma_{n,2}
  \sigma_{n,3}$ yields full order $p = 4$ and stage order $q = 4$ for all admissible ratios
  (`vsSdimsimOrderFour_satisfiesOrderConditions`).
- `main.tex:933`: Minor label typo printing $\mathcal{C}_3 \approx 2 \times 10^{-3}$ instead of
  $\mathcal{C}_4 = 3791/1620000 \approx 2.34 \times 10^{-3}$
  (`vsSdimsimOrderFour_principalErrorConst`).
-/

public section

namespace Papers.arxiv_2105_05668

/-! ### Explicit VS SDIMSIM of Order $p = 4$ (``, `main.tex:910-1681`) -/

private def ord4D (s1 s2 s3 : ℝ) : ℝ :=
  s1 * (s1 + s2) * (s1 + s2 + s3)

private noncomputable def ord4a21 (s1 s2 s3 : ℝ) : ℝ :=
  (-72 * s2 ^ 2 + 27 * s1 * s2 ^ 2 - 72 * s2 * s3 + 6 * s2 + 54 * s1 ^ 2 * s2 +
    27 * s1 * s2 * s3 - 288 * s1 * s2 - 216 * s1 ^ 2 + 27 * s1 ^ 3 + 3 * s3 -
    144 * s1 * s3 + 27 * s1 ^ 2 * s3 + 9 * s1 + 1) / (81 * ord4D s1 s2 s3)

private noncomputable def ord4a31 (s1 s2 s3 : ℝ) : ℝ :=
  (-7137 * s2 ^ 2 + 4482 * s1 * s2 ^ 2 - 7137 * s2 * s3 - 462 * s2 + 8964 * s1 ^ 2 * s2 +
    4482 * s1 * s2 * s3 - 28548 * s1 * s2 - 21411 * s1 ^ 2 + 4482 * s1 ^ 3 - 231 * s3 -
    14274 * s1 * s3 + 4482 * s1 ^ 2 * s3 - 693 * s1 - 286) / (4050 * ord4D s1 s2 s3)

private noncomputable def ord4a41 (s1 s2 s3 : ℝ) : ℝ :=
  (1215 * s1 * s2 ^ 2 - 11628 * s2 ^ 2 + 1215 * s1 * s2 * s3 + 642 * s2 + 2430 * s1 ^ 2 * s2 -
    11628 * s2 * s3 - 46512 * s1 * s2 - 34884 * s1 ^ 2 + 1215 * s1 ^ 3 + 321 * s3 +
    1215 * s1 ^ 2 * s3 - 23256 * s1 * s3 + 963 * s1 - 442) / (2250 * ord4D s1 s2 s3)

/-- First-derivative stage matrix $A(\sigma)$ entry function for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4A (s1 s2 s3 : ℝ) (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 1, 0 => ord4a21 s1 s2 s3 | 2, 0 => ord4a31 s1 s2 s3 | 2, 1 => -11 / 25
  | 3, 0 => ord4a41 s1 s2 s3 | 3, 1 => 11 / 10 | 3, 2 => -16 / 25 | _, _ => 0

/-- Second-derivative stage matrix $\overline{A}$ entry function for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4Abar (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 1, 0 => 1 / 2 | 2, 0 => 1 | 2, 1 => 1 / 4 | 3, 0 => 351 / 125 | 3, 2 => 42 / 125
  | _, _ => 0

private noncomputable def ord4u21 (s1 s2 s3 : ℝ) : ℝ :=
  (-3 * s1 ^ 2 - 24 * s1 ^ 3 + 432 * s1 ^ 4 - 2 * s1 * s3 - 24 * s1 ^ 2 * s3 -
    30 * s1 * s2 * s3 + 216 * s1 * s2 * s3 ^ 2 + 1080 * s1 ^ 2 * s2 * s3 +
    81 * s2 ^ 2 * s3 ^ 2 * s1 ^ 2 + 162 * s2 ^ 3 * s3 * s1 ^ 2 + 162 * s2 * s3 ^ 2 * s1 ^ 3 +
    486 * s1 ^ 3 * s2 ^ 2 * s3 + 486 * s1 ^ 4 * s2 * s3 + 648 * s1 * s2 ^ 2 * s3 -
    30 * s1 * s2 ^ 2 - s2 ^ 2 - s2 * s3 - 48 * s1 ^ 2 * s2 - 4 * s1 * s2 - 6 * s2 ^ 3 +
    72 * s2 ^ 4 + 81 * s1 ^ 6 + 1152 * s1 ^ 3 * s2 + 1080 * s1 ^ 2 * s2 ^ 2 +
    432 * s1 * s2 ^ 3 + 576 * s1 ^ 3 * s3 + 216 * s1 ^ 2 * s3 ^ 2 + 72 * s2 ^ 2 * s3 ^ 2 +
    144 * s2 ^ 3 * s3 + 486 * s1 ^ 4 * s2 ^ 2 + 162 * s1 ^ 5 * s3 + 81 * s1 ^ 4 * s3 ^ 2 +
    324 * s1 ^ 5 * s2 + 81 * s2 ^ 4 * s1 ^ 2 + 324 * s1 ^ 3 * s2 ^ 3 - 9 * s2 ^ 2 * s3 -
    3 * s2 * s3 ^ 2 - 6 * s1 * s3 ^ 2) / (81 * ord4D s1 s2 s3 ^ 2)

private noncomputable def ord4u22 (s1 s2 s3 : ℝ) : ℝ :=
  -(72 * s2 * s3 - 3 * s3 + 72 * s1 * s3 + 72 * s2 ^ 2 - 6 * s2 + 144 * s1 * s2 -
    6 * s1 - 1 + 72 * s1 ^ 2) / (81 * (s2 + s3) * s1 ^ 2 * s2)

private noncomputable def ord4u23 (s1 s2 s3 : ℝ) : ℝ :=
  (-3 * s3 + 72 * s1 * s3 - 1 + 72 * s1 ^ 2 - 3 * s2 - 6 * s1 + 72 * s1 * s2) /
    (81 * (s1 + s2) ^ 2 * s2 * s3)

private noncomputable def ord4u24 (s1 s2 s3 : ℝ) : ℝ :=
  -(72 * s1 ^ 2 - 6 * s1 + 72 * s1 * s2 - 1 - 3 * s2) /
    (81 * s3 * (s2 + s3) * (s1 + s2 + s3) ^ 2)

private noncomputable def ord4u31 (s1 s2 s3 : ℝ) : ℝ :=
  (2310 * s1 * s2 * s3 + 8100 * s1 ^ 2 * s2 ^ 3 * s3 + 4050 * s1 ^ 2 * s3 ^ 2 * s2 ^ 2 +
    107055 * s1 ^ 2 * s2 * s3 + 2310 * s1 * s2 ^ 2 + 286 * s2 * s3 + 1144 * s1 * s2 +
    3696 * s1 ^ 2 * s2 + 572 * s1 * s3 + 1848 * s1 ^ 2 * s3 + 231 * s2 * s3 ^ 2 +
    693 * s2 ^ 2 * s3 + 462 * s1 * s3 ^ 2 + 114192 * s1 ^ 3 * s2 + 107055 * s1 ^ 2 * s2 ^ 2 +
    57096 * s1 ^ 3 * s3 + 21411 * s1 ^ 2 * s3 ^ 2 + 14274 * s2 ^ 3 * s3 +
    7137 * s2 ^ 2 * s3 ^ 2 + 42822 * s1 * s2 ^ 3 + 4050 * s1 ^ 4 * s3 ^ 2 +
    4050 * s1 ^ 2 * s2 ^ 4 + 16200 * s1 ^ 3 * s2 ^ 3 + 24300 * s1 ^ 4 * s2 ^ 2 +
    8100 * s1 ^ 5 * s3 + 16200 * s1 ^ 5 * s2 + 21411 * s1 * s2 * s3 ^ 2 +
    24300 * s1 ^ 3 * s2 ^ 2 * s3 + 858 * s1 ^ 2 + 1848 * s1 ^ 3 + 42822 * s1 ^ 4 +
    24300 * s1 ^ 4 * s2 * s3 + 64233 * s1 * s2 ^ 2 * s3 + 8100 * s1 ^ 3 * s3 ^ 2 * s2 +
    286 * s2 ^ 2 + 462 * s2 ^ 3 + 7137 * s2 ^ 4 + 4050 * s1 ^ 6) / (4050 * ord4D s1 s2 s3 ^ 2)

private noncomputable def ord4u32 (s1 s2 s3 : ℝ) : ℝ :=
  -(7137 * s2 * s3 + 231 * s3 + 7137 * s1 * s3 + 7137 * s2 ^ 2 + 462 * s2 +
    14274 * s1 * s2 + 286 + 7137 * s1 ^ 2 + 462 * s1) / (4050 * (s2 + s3) * s1 ^ 2 * s2)

private noncomputable def ord4u33 (s1 s2 s3 : ℝ) : ℝ :=
  (231 * s3 + 7137 * s1 * s3 + 7137 * s1 * s2 + 231 * s2 + 462 * s1 + 286 + 7137 * s1 ^ 2) /
    (4050 * (s1 + s2) ^ 2 * s2 * s3)

private noncomputable def ord4u34 (s1 s2 s3 : ℝ) : ℝ :=
  -(7137 * s1 * s2 + 231 * s2 + 462 * s1 + 286 + 7137 * s1 ^ 2) /
    (4050 * s3 * (s2 + s3) * (s1 + s2 + s3) ^ 2)

private noncomputable def ord4u41 (s1 s2 s3 : ℝ) : ℝ :=
  (-3210 * s1 * s2 * s3 + 4500 * s1 ^ 2 * s2 ^ 3 * s3 + 2250 * s1 ^ 2 * s3 ^ 2 * s2 ^ 2 +
    174420 * s1 ^ 2 * s2 * s3 - 3210 * s1 * s2 ^ 2 + 442 * s2 * s3 + 1768 * s1 * s2 -
    5136 * s1 ^ 2 * s2 + 884 * s1 * s3 - 2568 * s1 ^ 2 * s3 - 321 * s2 * s3 ^ 2 -
    963 * s2 ^ 2 * s3 - 642 * s1 * s3 ^ 2 + 186048 * s1 ^ 3 * s2 + 174420 * s1 ^ 2 * s2 ^ 2 +
    93024 * s1 ^ 3 * s3 + 34884 * s1 ^ 2 * s3 ^ 2 + 23256 * s2 ^ 3 * s3 +
    11628 * s2 ^ 2 * s3 ^ 2 + 69768 * s1 * s2 ^ 3 + 2250 * s1 ^ 4 * s3 ^ 2 +
    2250 * s1 ^ 2 * s2 ^ 4 + 9000 * s1 ^ 3 * s2 ^ 3 + 13500 * s1 ^ 4 * s2 ^ 2 +
    4500 * s1 ^ 5 * s3 + 9000 * s1 ^ 5 * s2 + 34884 * s1 * s2 * s3 ^ 2 +
    13500 * s1 ^ 3 * s2 ^ 2 * s3 + 1326 * s1 ^ 2 - 2568 * s1 ^ 3 + 69768 * s1 ^ 4 +
    13500 * s1 ^ 4 * s2 * s3 + 104652 * s1 * s2 ^ 2 * s3 + 4500 * s1 ^ 3 * s3 ^ 2 * s2 +
    442 * s2 ^ 2 - 642 * s2 ^ 3 + 11628 * s2 ^ 4 + 2250 * s1 ^ 6) / (2250 * ord4D s1 s2 s3 ^ 2)

private noncomputable def ord4u42 (s1 s2 s3 : ℝ) : ℝ :=
  -(11628 * s2 * s3 - 321 * s3 + 11628 * s1 * s3 + 11628 * s2 ^ 2 - 642 * s2 +
    23256 * s1 * s2 - 642 * s1 + 11628 * s1 ^ 2 + 442) / (2250 * (s2 + s3) * s1 ^ 2 * s2)

private noncomputable def ord4u43 (s1 s2 s3 : ℝ) : ℝ :=
  (-321 * s3 + 11628 * s1 * s3 + 11628 * s1 * s2 - 321 * s2 - 642 * s1 + 442 +
    11628 * s1 ^ 2) / (2250 * (s1 + s2) ^ 2 * s2 * s3)

private noncomputable def ord4u44 (s1 s2 s3 : ℝ) : ℝ :=
  -(11628 * s1 * s2 - 321 * s2 - 642 * s1 + 442 + 11628 * s1 ^ 2) /
    (2250 * s3 * (s2 + s3) * (s1 + s2 + s3) ^ 2)

/-- Input-to-stage matrix $U(\sigma)$ entry function for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4U (s1 s2 s3 : ℝ) (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => 1
  | 1, 0 => ord4u21 s1 s2 s3 | 1, 1 => ord4u22 s1 s2 s3 | 1, 2 => ord4u23 s1 s2 s3
  | 1, 3 => ord4u24 s1 s2 s3 | 2, 0 => ord4u31 s1 s2 s3 | 2, 1 => ord4u32 s1 s2 s3
  | 2, 2 => ord4u33 s1 s2 s3 | 2, 3 => ord4u34 s1 s2 s3 | 3, 0 => ord4u41 s1 s2 s3
  | 3, 1 => ord4u42 s1 s2 s3 | 3, 2 => ord4u43 s1 s2 s3 | 3, 3 => ord4u44 s1 s2 s3
  | _, _ => 0

private noncomputable def ord4b11 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 + 9 / 4 * s1 * s2 ^ 2 -
    77 / 200 * s2 * s3 + 11 / 8 * s1 * s2 + 9 / 4 * s1 ^ 2 * s2 - 77 / 200 * s1 * s3 -
    63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 - 63 / 100 * s2 ^ 2 * s3 -
    63 / 100 * s1 * s3 ^ 2 + 9 / 8 * s1 ^ 3 * s2 + 27 / 16 * s1 ^ 2 * s2 ^ 2 -
    63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 - 63 / 200 * s2 ^ 3 * s3 -
    189 / 400 * s2 ^ 2 * s3 ^ 2 + 9 / 8 * s1 * s2 ^ 3 - 189 / 200 * s1 * s2 * s3 ^ 2 -
    77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 1 / 2 * s1 + 1 / 4 * s2 - 7 / 100 * s3 +
    11 / 8 * s1 ^ 2 + 3 / 2 * s1 ^ 3 + 9 / 16 * s1 ^ 4 - 63 / 800 * s3 ^ 4 -
    189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 - 21 / 100 * s3 ^ 3 +
    11 / 16 * s2 ^ 2 + 3 / 4 * s2 ^ 3 + 9 / 32 * s2 ^ 4 + 79159 / 50000

private noncomputable def ord4b11Literal (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 + 9 / 4 * s1 * s2 ^ 2 +
    77 / 200 * s2 * s3 + 11 / 8 * s1 * s2 + 9 / 4 * s1 ^ 2 * s2 - 77 / 200 * s1 * s3 -
    63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 - 63 / 100 * s2 ^ 2 * s3 -
    63 / 100 * s1 * s3 ^ 2 + 9 / 8 * s1 ^ 3 * s2 + 27 / 16 * s1 ^ 2 * s2 ^ 2 -
    63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 - 63 / 200 * s2 ^ 3 * s3 -
    189 / 400 * s2 ^ 2 * s3 ^ 2 + 9 / 8 * s1 * s2 ^ 3 - 189 / 200 * s1 * s2 * s3 ^ 2 -
    77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 1 / 2 * s1 + 1 / 4 * s2 - 7 / 100 * s3 +
    11 / 8 * s1 ^ 2 + 3 / 2 * s1 ^ 3 + 9 / 16 * s1 ^ 4 - 63 / 800 * s3 ^ 4 -
    189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 - 21 / 100 * s3 ^ 3 +
    11 / 16 * s2 ^ 2 + 3 / 4 * s2 ^ 3 + 9 / 32 * s2 ^ 4 + 79159 / 50000

private noncomputable def ord4b11Juxt (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 +
    (9 / 4 * s1 * s2 ^ 2) * (77 / 200 * s2 * s3) + 11 / 8 * s1 * s2 + 9 / 4 * s1 ^ 2 * s2 -
    77 / 200 * s1 * s3 - 63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 -
    63 / 100 * s2 ^ 2 * s3 - 63 / 100 * s1 * s3 ^ 2 + 9 / 8 * s1 ^ 3 * s2 +
    27 / 16 * s1 ^ 2 * s2 ^ 2 - 63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 -
    63 / 200 * s2 ^ 3 * s3 - 189 / 400 * s2 ^ 2 * s3 ^ 2 + 9 / 8 * s1 * s2 ^ 3 -
    189 / 200 * s1 * s2 * s3 ^ 2 - 77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 1 / 2 * s1 +
    1 / 4 * s2 - 7 / 100 * s3 + 11 / 8 * s1 ^ 2 + 3 / 2 * s1 ^ 3 + 9 / 16 * s1 ^ 4 -
    63 / 800 * s3 ^ 4 - 189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 -
    21 / 100 * s3 ^ 3 + 11 / 16 * s2 ^ 2 + 3 / 4 * s2 ^ 3 + 9 / 32 * s2 ^ 4 + 79159 / 50000

private noncomputable def ord4b12 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 20 * s1 * s2 * s3 + 567 / 200 * s1 ^ 2 * s2 * s3 - 45 / 8 * s1 * s2 ^ 2 +
    63 / 100 * s2 * s3 - 9 / 4 * s1 * s2 - 45 / 8 * s1 ^ 2 * s2 + 63 / 100 * s1 * s3 +
    63 / 40 * s1 ^ 2 * s3 + 63 / 40 * s2 * s3 ^ 2 + 63 / 40 * s2 ^ 2 * s3 +
    63 / 40 * s1 * s3 ^ 2 - 27 / 8 * s1 ^ 3 * s2 - 81 / 16 * s1 ^ 2 * s2 ^ 2 +
    189 / 200 * s1 ^ 3 * s3 + 567 / 400 * s1 ^ 2 * s3 ^ 2 + 189 / 200 * s2 ^ 3 * s3 +
    567 / 400 * s2 ^ 2 * s3 ^ 2 - 27 / 8 * s1 * s2 ^ 3 + 567 / 200 * s1 * s2 * s3 ^ 2 +
    63 / 200 * s3 ^ 2 + 189 / 200 * s1 * s3 ^ 3 - 5661 / 3125 - 9 / 4 * s1 ^ 2 - 15 / 4 * s1 ^ 3 -
    27 / 16 * s1 ^ 4 + 189 / 800 * s3 ^ 4 + 567 / 200 * s1 * s2 ^ 2 * s3 +
    189 / 200 * s2 * s3 ^ 3 + 21 / 40 * s3 ^ 3 - 9 / 8 * s2 ^ 2 - 15 / 8 * s2 ^ 3 - 27 / 32 * s2 ^ 4

private noncomputable def ord4b13 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 25 * s1 * s2 * s3 - 567 / 200 * s1 ^ 2 * s2 * s3 + 9 / 2 * s1 * s2 ^ 2 -
    63 / 200 * s2 * s3 + 9 / 8 * s1 * s2 + 9 / 2 * s1 ^ 2 * s2 - 63 / 200 * s1 * s3 -
    63 / 50 * s1 ^ 2 * s3 - 63 / 50 * s2 * s3 ^ 2 - 63 / 50 * s2 ^ 2 * s3 -
    63 / 50 * s1 * s3 ^ 2 + 27 / 8 * s1 ^ 3 * s2 + 81 / 16 * s1 ^ 2 * s2 ^ 2 -
    189 / 200 * s1 ^ 3 * s3 - 567 / 400 * s1 ^ 2 * s3 ^ 2 - 189 / 200 * s2 ^ 3 * s3 -
    567 / 400 * s2 ^ 2 * s3 ^ 2 + 27 / 8 * s1 * s2 ^ 3 - 567 / 200 * s1 * s2 * s3 ^ 2 -
    63 / 400 * s3 ^ 2 - 189 / 200 * s1 * s3 ^ 3 + 9 / 8 * s1 ^ 2 + 3 * s1 ^ 3 + 27 / 16 * s1 ^ 4 -
    189 / 800 * s3 ^ 4 + 64413 / 50000 - 567 / 200 * s1 * s2 ^ 2 * s3 -
    189 / 200 * s2 * s3 ^ 3 - 21 / 50 * s3 ^ 3 + 9 / 16 * s2 ^ 2 + 3 / 2 * s2 ^ 3 + 27 / 32 * s2 ^ 4

private noncomputable def ord4b14 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 100 * s1 * s2 * s3 + 189 / 200 * s1 ^ 2 * s2 * s3 - 9 / 8 * s1 * s2 ^ 2 +
    7 / 100 * s2 * s3 - 1 / 4 * s1 * s2 - 9 / 8 * s1 ^ 2 * s2 + 7 / 100 * s1 * s3 +
    63 / 200 * s1 ^ 2 * s3 + 63 / 200 * s2 * s3 ^ 2 + 63 / 200 * s2 ^ 2 * s3 +
    63 / 200 * s1 * s3 ^ 2 - 9 / 8 * s1 ^ 3 * s2 - 27 / 16 * s1 ^ 2 * s2 ^ 2 +
    63 / 200 * s1 ^ 3 * s3 + 189 / 400 * s1 ^ 2 * s3 ^ 2 + 63 / 200 * s2 ^ 3 * s3 +
    189 / 400 * s2 ^ 2 * s3 ^ 2 - 9 / 8 * s1 * s2 ^ 3 + 189 / 200 * s1 * s2 * s3 ^ 2 +
    7 / 200 * s3 ^ 2 + 63 / 200 * s1 * s3 ^ 3 - 1 / 4 * s1 ^ 2 - 3 / 4 * s1 ^ 3 - 9 / 16 * s1 ^ 4 +
    63 / 800 * s3 ^ 4 - 749 / 12500 + 189 / 200 * s1 * s2 ^ 2 * s3 + 63 / 200 * s2 * s3 ^ 3 +
    21 / 200 * s3 ^ 3 - 1 / 8 * s2 ^ 2 - 3 / 8 * s2 ^ 3 - 9 / 32 * s2 ^ 4

private noncomputable def ord4b21 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 + 9 / 4 * s1 * s2 ^ 2 -
    77 / 200 * s2 * s3 + 11 / 8 * s1 * s2 + 9 / 4 * s1 ^ 2 * s2 - 77 / 200 * s1 * s3 -
    63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 - 63 / 100 * s2 ^ 2 * s3 -
    63 / 100 * s1 * s3 ^ 2 + 9 / 8 * s1 ^ 3 * s2 + 27 / 16 * s1 ^ 2 * s2 ^ 2 -
    63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 - 63 / 200 * s2 ^ 3 * s3 -
    189 / 400 * s2 ^ 2 * s3 ^ 2 + 9 / 8 * s1 * s2 ^ 3 - 189 / 200 * s1 * s2 * s3 ^ 2 -
    77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 72909 / 50000 + 1 / 2 * s1 + 1 / 4 * s2 -
    7 / 100 * s3 + 11 / 8 * s1 ^ 2 + 3 / 2 * s1 ^ 3 + 9 / 16 * s1 ^ 4 - 63 / 800 * s3 ^ 4 -
    189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 - 21 / 100 * s3 ^ 3 +
    11 / 16 * s2 ^ 2 + 3 / 4 * s2 ^ 3 + 9 / 32 * s2 ^ 4

private noncomputable def ord4b22 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 20 * s1 * s2 * s3 + 567 / 200 * s1 ^ 2 * s2 * s3 - 45 / 8 * s1 * s2 ^ 2 +
    63 / 100 * s2 * s3 - 9 / 4 * s1 * s2 - 45 / 8 * s1 ^ 2 * s2 + 63 / 100 * s1 * s3 +
    63 / 40 * s1 ^ 2 * s3 + 63 / 40 * s2 * s3 ^ 2 + 63 / 40 * s2 ^ 2 * s3 +
    63 / 40 * s1 * s3 ^ 2 - 27 / 8 * s1 ^ 3 * s2 - 81 / 16 * s1 ^ 2 * s2 ^ 2 +
    189 / 200 * s1 ^ 3 * s3 + 567 / 400 * s1 ^ 2 * s3 ^ 2 + 189 / 200 * s2 ^ 3 * s3 +
    567 / 400 * s2 ^ 2 * s3 ^ 2 - 27 / 8 * s1 * s2 ^ 3 + 567 / 200 * s1 * s2 * s3 ^ 2 -
    54663 / 25000 + 63 / 200 * s3 ^ 2 + 189 / 200 * s1 * s3 ^ 3 - 9 / 4 * s1 ^ 2 -
    15 / 4 * s1 ^ 3 - 27 / 16 * s1 ^ 4 + 189 / 800 * s3 ^ 4 + 567 / 200 * s1 * s2 ^ 2 * s3 +
    189 / 200 * s2 * s3 ^ 3 + 21 / 40 * s3 ^ 3 - 9 / 8 * s2 ^ 2 - 15 / 8 * s2 ^ 3 - 27 / 32 * s2 ^ 4

private noncomputable def ord4b23 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 25 * s1 * s2 * s3 - 567 / 200 * s1 ^ 2 * s2 * s3 + 45663 / 50000 +
    9 / 2 * s1 * s2 ^ 2 - 63 / 200 * s2 * s3 + 9 / 8 * s1 * s2 + 9 / 2 * s1 ^ 2 * s2 -
    63 / 200 * s1 * s3 - 63 / 50 * s1 ^ 2 * s3 - 63 / 50 * s2 * s3 ^ 2 -
    63 / 50 * s2 ^ 2 * s3 - 63 / 50 * s1 * s3 ^ 2 + 27 / 8 * s1 ^ 3 * s2 +
    81 / 16 * s1 ^ 2 * s2 ^ 2 - 189 / 200 * s1 ^ 3 * s3 - 567 / 400 * s1 ^ 2 * s3 ^ 2 -
    189 / 200 * s2 ^ 3 * s3 - 567 / 400 * s2 ^ 2 * s3 ^ 2 + 27 / 8 * s1 * s2 ^ 3 -
    567 / 200 * s1 * s2 * s3 ^ 2 - 63 / 400 * s3 ^ 2 - 189 / 200 * s1 * s3 ^ 3 +
    9 / 8 * s1 ^ 2 + 3 * s1 ^ 3 + 27 / 16 * s1 ^ 4 - 189 / 800 * s3 ^ 4 -
    567 / 200 * s1 * s2 ^ 2 * s3 - 189 / 200 * s2 * s3 ^ 3 - 21 / 50 * s3 ^ 3 +
    9 / 16 * s2 ^ 2 + 3 / 2 * s2 ^ 3 + 27 / 32 * s2 ^ 4

private noncomputable def ord4b24 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 100 * s1 * s2 * s3 - 4623 / 25000 + 189 / 200 * s1 ^ 2 * s2 * s3 -
    9 / 8 * s1 * s2 ^ 2 + 7 / 100 * s2 * s3 - 1 / 4 * s1 * s2 - 9 / 8 * s1 ^ 2 * s2 +
    7 / 100 * s1 * s3 + 63 / 200 * s1 ^ 2 * s3 + 63 / 200 * s2 * s3 ^ 2 +
    63 / 200 * s2 ^ 2 * s3 + 63 / 200 * s1 * s3 ^ 2 - 9 / 8 * s1 ^ 3 * s2 -
    27 / 16 * s1 ^ 2 * s2 ^ 2 + 63 / 200 * s1 ^ 3 * s3 + 189 / 400 * s1 ^ 2 * s3 ^ 2 +
    63 / 200 * s2 ^ 3 * s3 + 189 / 400 * s2 ^ 2 * s3 ^ 2 - 9 / 8 * s1 * s2 ^ 3 +
    189 / 200 * s1 * s2 * s3 ^ 2 + 7 / 200 * s3 ^ 2 + 63 / 200 * s1 * s3 ^ 3 - 1 / 4 * s1 ^ 2 -
    3 / 4 * s1 ^ 3 - 9 / 16 * s1 ^ 4 + 63 / 800 * s3 ^ 4 + 189 / 200 * s1 * s2 ^ 2 * s3 +
    63 / 200 * s2 * s3 ^ 3 + 21 / 200 * s3 ^ 3 - 1 / 8 * s2 ^ 2 - 3 / 8 * s2 ^ 3 - 9 / 32 * s2 ^ 4

private noncomputable def ord4b31 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 + 9 / 4 * s1 * s2 ^ 2 -
    77 / 200 * s2 * s3 + 11 / 8 * s1 * s2 + 9 / 4 * s1 ^ 2 * s2 - 77 / 200 * s1 * s3 -
    63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 - 63 / 100 * s2 ^ 2 * s3 -
    63 / 100 * s1 * s3 ^ 2 + 9 / 8 * s1 ^ 3 * s2 + 27 / 16 * s1 ^ 2 * s2 ^ 2 -
    63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 - 63 / 200 * s2 ^ 3 * s3 -
    189 / 400 * s2 ^ 2 * s3 ^ 2 + 9 / 8 * s1 * s2 ^ 3 - 189 / 200 * s1 * s2 * s3 ^ 2 -
    77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 72909 / 50000 - 1 / 2 * s1 + 1 / 4 * s2 -
    7 / 100 * s3 - 11 / 8 * s1 ^ 2 - 3 / 2 * s1 ^ 3 - 9 / 16 * s1 ^ 4 - 63 / 800 * s3 ^ 4 -
    189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 - 21 / 100 * s3 ^ 3 +
    11 / 16 * s2 ^ 2 + 3 / 4 * s2 ^ 3 + 9 / 32 * s2 ^ 4

private noncomputable def ord4b32 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 20 * s1 * s2 * s3 + 567 / 200 * s1 ^ 2 * s2 * s3 - 45 / 8 * s1 * s2 ^ 2 +
    63 / 100 * s2 * s3 - 9 / 4 * s1 * s2 - 45 / 8 * s1 ^ 2 * s2 + 63 / 100 * s1 * s3 +
    63 / 40 * s1 ^ 2 * s3 + 63 / 40 * s2 * s3 ^ 2 + 63 / 40 * s2 ^ 2 * s3 +
    63 / 40 * s1 * s3 ^ 2 - 27 / 8 * s1 ^ 3 * s2 - 81 / 16 * s1 ^ 2 * s2 ^ 2 +
    189 / 200 * s1 ^ 3 * s3 + 567 / 400 * s1 ^ 2 * s3 ^ 2 + 189 / 200 * s2 ^ 3 * s3 +
    567 / 400 * s2 ^ 2 * s3 ^ 2 - 27 / 8 * s1 * s2 ^ 3 + 567 / 200 * s1 * s2 * s3 ^ 2 -
    54663 / 25000 + 63 / 200 * s3 ^ 2 + 189 / 200 * s1 * s3 ^ 3 + 9 / 4 * s1 ^ 2 +
    15 / 4 * s1 ^ 3 + 27 / 16 * s1 ^ 4 + 189 / 800 * s3 ^ 4 + 567 / 200 * s1 * s2 ^ 2 * s3 +
    189 / 200 * s2 * s3 ^ 3 + 21 / 40 * s3 ^ 3 - 9 / 8 * s2 ^ 2 - 15 / 8 * s2 ^ 3 - 27 / 32 * s2 ^ 4

private noncomputable def ord4b33 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 25 * s1 * s2 * s3 - 567 / 200 * s1 ^ 2 * s2 * s3 + 45663 / 50000 +
    9 / 2 * s1 * s2 ^ 2 - 63 / 200 * s2 * s3 + 9 / 8 * s1 * s2 + 9 / 2 * s1 ^ 2 * s2 -
    63 / 200 * s1 * s3 - 63 / 50 * s1 ^ 2 * s3 - 63 / 50 * s2 * s3 ^ 2 -
    63 / 50 * s2 ^ 2 * s3 - 63 / 50 * s1 * s3 ^ 2 + 27 / 8 * s1 ^ 3 * s2 +
    81 / 16 * s1 ^ 2 * s2 ^ 2 - 189 / 200 * s1 ^ 3 * s3 - 567 / 400 * s1 ^ 2 * s3 ^ 2 -
    189 / 200 * s2 ^ 3 * s3 - 567 / 400 * s2 ^ 2 * s3 ^ 2 + 27 / 8 * s1 * s2 ^ 3 -
    567 / 200 * s1 * s2 * s3 ^ 2 - 63 / 400 * s3 ^ 2 - 189 / 200 * s1 * s3 ^ 3 -
    9 / 8 * s1 ^ 2 - 3 * s1 ^ 3 - 27 / 16 * s1 ^ 4 - 189 / 800 * s3 ^ 4 -
    567 / 200 * s1 * s2 ^ 2 * s3 - 189 / 200 * s2 * s3 ^ 3 - 21 / 50 * s3 ^ 3 +
    9 / 16 * s2 ^ 2 + 3 / 2 * s2 ^ 3 + 27 / 32 * s2 ^ 4

private noncomputable def ord4b34 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 100 * s1 * s2 * s3 - 4623 / 25000 + 189 / 200 * s1 ^ 2 * s2 * s3 -
    9 / 8 * s1 * s2 ^ 2 + 7 / 100 * s2 * s3 - 1 / 4 * s1 * s2 - 9 / 8 * s1 ^ 2 * s2 +
    7 / 100 * s1 * s3 + 63 / 200 * s1 ^ 2 * s3 + 63 / 200 * s2 * s3 ^ 2 +
    63 / 200 * s2 ^ 2 * s3 + 63 / 200 * s1 * s3 ^ 2 - 9 / 8 * s1 ^ 3 * s2 -
    27 / 16 * s1 ^ 2 * s2 ^ 2 + 63 / 200 * s1 ^ 3 * s3 + 189 / 400 * s1 ^ 2 * s3 ^ 2 +
    63 / 200 * s2 ^ 3 * s3 + 189 / 400 * s2 ^ 2 * s3 ^ 2 - 9 / 8 * s1 * s2 ^ 3 +
    189 / 200 * s1 * s2 * s3 ^ 2 + 7 / 200 * s3 ^ 2 + 63 / 200 * s1 * s3 ^ 3 + 1 / 4 * s1 ^ 2 +
    3 / 4 * s1 ^ 3 + 9 / 16 * s1 ^ 4 + 63 / 800 * s3 ^ 4 + 189 / 200 * s1 * s2 ^ 2 * s3 +
    63 / 200 * s2 * s3 ^ 3 + 21 / 200 * s3 ^ 3 - 1 / 8 * s2 ^ 2 - 3 / 8 * s2 ^ 3 - 9 / 32 * s2 ^ 4

private noncomputable def ord4b41 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 50 * s1 * s2 * s3 - 189 / 200 * s1 ^ 2 * s2 * s3 - 27 / 4 * s1 * s2 ^ 2 -
    77 / 200 * s2 * s3 - 33 / 8 * s1 * s2 - 27 / 4 * s1 ^ 2 * s2 - 77 / 200 * s1 * s3 -
    63 / 100 * s1 ^ 2 * s3 - 63 / 100 * s2 * s3 ^ 2 - 63 / 100 * s2 ^ 2 * s3 -
    63 / 100 * s1 * s3 ^ 2 - 27 / 8 * s1 ^ 3 * s2 - 81 / 16 * s1 ^ 2 * s2 ^ 2 -
    63 / 200 * s1 ^ 3 * s3 - 189 / 400 * s1 ^ 2 * s3 ^ 2 - 63 / 200 * s2 ^ 3 * s3 -
    189 / 400 * s2 ^ 2 * s3 ^ 2 - 27 / 8 * s1 * s2 ^ 3 - 189 / 200 * s1 * s2 * s3 ^ 2 -
    77 / 400 * s3 ^ 2 - 63 / 200 * s1 * s3 ^ 3 + 72909 / 50000 - 1 / 2 * s1 - 3 / 4 * s2 -
    7 / 100 * s3 - 11 / 8 * s1 ^ 2 - 3 / 2 * s1 ^ 3 - 9 / 16 * s1 ^ 4 - 63 / 800 * s3 ^ 4 -
    189 / 200 * s1 * s2 ^ 2 * s3 - 63 / 200 * s2 * s3 ^ 3 - 21 / 100 * s3 ^ 3 -
    33 / 16 * s2 ^ 2 - 9 / 4 * s2 ^ 3 - 27 / 32 * s2 ^ 4

private noncomputable def ord4b42 (s1 s2 s3 : ℝ) : ℝ :=
  63 / 20 * s1 * s2 * s3 + 567 / 200 * s1 ^ 2 * s2 * s3 + 135 / 8 * s1 * s2 ^ 2 +
    63 / 100 * s2 * s3 + 27 / 4 * s1 * s2 + 135 / 8 * s1 ^ 2 * s2 + 63 / 100 * s1 * s3 +
    63 / 40 * s1 ^ 2 * s3 + 63 / 40 * s2 * s3 ^ 2 + 63 / 40 * s2 ^ 2 * s3 +
    63 / 40 * s1 * s3 ^ 2 + 81 / 8 * s1 ^ 3 * s2 + 243 / 16 * s1 ^ 2 * s2 ^ 2 +
    189 / 200 * s1 ^ 3 * s3 + 567 / 400 * s1 ^ 2 * s3 ^ 2 + 189 / 200 * s2 ^ 3 * s3 +
    567 / 400 * s2 ^ 2 * s3 ^ 2 + 81 / 8 * s1 * s2 ^ 3 + 567 / 200 * s1 * s2 * s3 ^ 2 -
    54663 / 25000 + 63 / 200 * s3 ^ 2 + 189 / 200 * s1 * s3 ^ 3 + 9 / 4 * s1 ^ 2 +
    15 / 4 * s1 ^ 3 + 27 / 16 * s1 ^ 4 + 189 / 800 * s3 ^ 4 + 567 / 200 * s1 * s2 ^ 2 * s3 +
    189 / 200 * s2 * s3 ^ 3 + 21 / 40 * s3 ^ 3 + 27 / 8 * s2 ^ 2 + 45 / 8 * s2 ^ 3 +
    81 / 32 * s2 ^ 4

private noncomputable def ord4b43 (s1 s2 s3 : ℝ) : ℝ :=
  -63 / 25 * s1 * s2 * s3 - 567 / 200 * s1 ^ 2 * s2 * s3 + 45663 / 50000 -
    27 / 2 * s1 * s2 ^ 2 - 63 / 200 * s2 * s3 - 27 / 8 * s1 * s2 - 27 / 2 * s1 ^ 2 * s2 -
    63 / 200 * s1 * s3 - 63 / 50 * s1 ^ 2 * s3 - 63 / 50 * s2 * s3 ^ 2 -
    63 / 50 * s2 ^ 2 * s3 - 63 / 50 * s1 * s3 ^ 2 - 81 / 8 * s1 ^ 3 * s2 -
    243 / 16 * s1 ^ 2 * s2 ^ 2 - 189 / 200 * s1 ^ 3 * s3 - 567 / 400 * s1 ^ 2 * s3 ^ 2 -
    189 / 200 * s2 ^ 3 * s3 - 567 / 400 * s2 ^ 2 * s3 ^ 2 - 81 / 8 * s1 * s2 ^ 3 -
    567 / 200 * s1 * s2 * s3 ^ 2 - 63 / 400 * s3 ^ 2 - 189 / 200 * s1 * s3 ^ 3 -
    9 / 8 * s1 ^ 2 - 3 * s1 ^ 3 - 27 / 16 * s1 ^ 4 - 189 / 800 * s3 ^ 4 -
    567 / 200 * s1 * s2 ^ 2 * s3 - 189 / 200 * s2 * s3 ^ 3 - 21 / 50 * s3 ^ 3 -
    27 / 16 * s2 ^ 2 - 9 / 2 * s2 ^ 3 - 81 / 32 * s2 ^ 4

private noncomputable def ord4b44 (s1 s2 s3 : ℝ) : ℝ :=
  27 / 8 * s1 * s2 ^ 2 - 4623 / 25000 + 7 / 200 * s3 ^ 2 + 63 / 800 * s3 ^ 4 +
    21 / 200 * s3 ^ 3 + 63 / 200 * s1 * s3 ^ 3 + 7 / 100 * s1 * s3 + 63 / 200 * s2 * s3 ^ 3 +
    27 / 32 * s2 ^ 4 + 9 / 8 * s2 ^ 3 + 3 / 8 * s2 ^ 2 + 3 / 4 * s1 * s2 +
    63 / 200 * s2 ^ 2 * s3 + 63 / 200 * s1 * s3 ^ 2 + 189 / 400 * s2 ^ 2 * s3 ^ 2 +
    63 / 200 * s2 ^ 3 * s3 + 189 / 400 * s1 ^ 2 * s3 ^ 2 + 63 / 200 * s1 ^ 3 * s3 +
    63 / 200 * s1 ^ 2 * s3 + 7 / 100 * s2 * s3 + 27 / 8 * s1 ^ 2 * s2 + 27 / 8 * s1 * s2 ^ 3 +
    81 / 16 * s1 ^ 2 * s2 ^ 2 + 27 / 8 * s1 ^ 3 * s2 + 63 / 200 * s2 * s3 ^ 2 +
    189 / 200 * s1 ^ 2 * s2 * s3 + 189 / 200 * s1 * s2 ^ 2 * s3 +
    189 / 200 * s1 * s2 * s3 ^ 2 + 63 / 100 * s1 * s2 * s3 + 1 / 4 * s1 ^ 2 + 3 / 4 * s1 ^ 3 +
    9 / 16 * s1 ^ 4

/-- Corrected first-derivative output matrix $B(\sigma)$ entry function for the order-$4$ VS
SDIMSIM. -/
noncomputable def ord4B (s1 s2 s3 : ℝ) (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with
  | 0, 0 => ord4b11 s1 s2 s3 | 0, 1 => ord4b12 s1 s2 s3 | 0, 2 => ord4b13 s1 s2 s3
  | 0, 3 => ord4b14 s1 s2 s3 | 1, 0 => ord4b21 s1 s2 s3 | 1, 1 => ord4b22 s1 s2 s3
  | 1, 2 => ord4b23 s1 s2 s3 | 1, 3 => ord4b24 s1 s2 s3 | 2, 0 => ord4b31 s1 s2 s3
  | 2, 1 => ord4b32 s1 s2 s3 | 2, 2 => ord4b33 s1 s2 s3 | 2, 3 => ord4b34 s1 s2 s3
  | 3, 0 => ord4b41 s1 s2 s3 | 3, 1 => ord4b42 s1 s2 s3 | 3, 2 => ord4b43 s1 s2 s3
  | _, _ => ord4b44 s1 s2 s3

/-- Sign-flipped output matrix $B(\sigma)$ entry function for `vsSdimsimOrderFourLiteral`. -/
noncomputable def ord4BLiteral (s1 s2 s3 : ℝ) (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with | 0, 0 => ord4b11Literal s1 s2 s3 | _, _ => ord4B s1 s2 s3 i j

/-- Juxtaposition output matrix $B(\sigma)$ entry function for `vsSdimsimOrderFourJuxt`. -/
noncomputable def ord4BJuxt (s1 s2 s3 : ℝ) (i j : Fin 4) : ℝ :=
  match (i : ℕ), (j : ℕ) with | 0, 0 => ord4b11Juxt s1 s2 s3 | _, _ => ord4B s1 s2 s3 i j

/-- Second-derivative output matrix $\overline{B}$ row entries for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4Bbar (j : Fin 4) : ℝ :=
  match (j : ℕ) with | 0 => 6211 / 25000 | 1 => 2 / 25 | 2 => -147 / 6250 | _ => 0

/-- Weight vector $v_4$ entries for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4V (j : Fin 4) : ℝ :=
  match (j : ℕ) with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 8 / 25 | _ => -7 / 100

/-- Abscissa vector $c = [0, 1/3, 2/3, 1]^T$ entries for the order-$4$ VS SDIMSIM. -/
noncomputable def ord4c (i : Fin 4) : ℝ :=
  match (i : ℕ) with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1

/-- Rank-one zero-stability weight vector $v_4 = [1/2, 1/4, 8/25, -7/100]^T$ for the explicit
order-$4$ VS SDIMSIM (`main.tex:987-992`). -/
noncomputable def vsSdimsimOrderFourWeight (j : Fin 4) : ℝ := ord4V j

/-- Definitional unfolding of `vsSdimsimOrderFourWeight`. -/
lemma vsSdimsimOrderFourWeight_def : vsSdimsimOrderFourWeight = fun j : Fin 4 ↦ ord4V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderFourWeight`. -/
@[simp, grind =] lemma vsSdimsimOrderFourWeight_apply (j : Fin 4) :
    vsSdimsimOrderFourWeight j = ord4V j := by rfl

/-- Explicit four-stage, four-value VS SDIMSIM of order $p = 4$ and stage order $q = 4$ with
abscissa vector $c = [0, 1/3, 2/3, 1]^T$ (``, `main.tex:913, 935-1681`), using the
sign-corrected $-\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ term in $b_{11}(\sigma_n)$. -/
noncomputable def vsSdimsimOrderFour : VSSDIMSIM 4 4 3 where
  A σ := Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
  Abar _ := Matrix.of fun i j ↦ ord4Abar i j
  U σ := Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
  B σ := Matrix.of fun i j ↦ ord4B (σ 0) (σ 1) (σ 2) i j
  Bbar _ := Matrix.of fun _ j ↦ ord4Bbar j
  V _ := Matrix.of fun _ j ↦ ord4V j
  c _ := ord4c

/-- Definitional unfolding of `vsSdimsimOrderFour`. -/
lemma vsSdimsimOrderFour_def : vsSdimsimOrderFour =
    { A := fun σ ↦ Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
      Abar := fun _ ↦ Matrix.of fun i j ↦ ord4Abar i j
      U := fun σ ↦ Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
      B := fun σ ↦ Matrix.of fun i j ↦ ord4B (σ 0) (σ 1) (σ 2) i j
      Bbar := fun _ ↦ Matrix.of fun _ j ↦ ord4Bbar j
      V := fun _ ↦ Matrix.of fun _ j ↦ ord4V j
      c := fun _ ↦ ord4c } := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.A`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_A_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.A σ i j = ord4A (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_Abar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.Abar σ i j = ord4Abar i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.U`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_U_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.U σ i j = ord4U (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.B`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_B_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.B σ i j = ord4B (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_Bbar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.Bbar σ i j = ord4Bbar j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFour.V`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_V_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFour.V σ i j = ord4V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderFour.c`. -/
@[simp, grind =] lemma vsSdimsimOrderFour_c_apply (σ : Fin 3 → ℝ) (i : Fin 4) :
    vsSdimsimOrderFour.c σ i = ord4c i := by rfl

/-- `vsSdimsimOrderFour` is an explicit VS SDIMSIM ($A_{ij} = \overline{A}_{ij} = 0$ for
$i \le j$). -/
theorem vsSdimsimOrderFour_isExplicit : vsSdimsimOrderFour.IsExplicit := by
  rw [VSSDIMSIM.isExplicit_def]; intro σ i j hij
  fin_cases i <;> fin_cases j <;> simp_all [ord4A, ord4Abar]

/-- `vsSdimsimOrderFour` has rank-one propagation matrix $V(\sigma) = e v_4^T$ with
$v_4^T e = 1$ (`main.tex:987-992`). -/
theorem vsSdimsimOrderFour_hasRankOneV :
    vsSdimsimOrderFour.HasRankOneV (fun _ ↦ vsSdimsimOrderFourWeight) := by
  rw [VSSDIMSIM.hasRankOneV_def]; intro σ; refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, ord4V]
  · simp only [Fin.sum_univ_four, vsSdimsimOrderFourWeight_apply, ord4V]; norm_num

private lemma vsSdimsimOrderFour_stageOC {σ : Fin 3 → ℝ}
    (h0 : σ 0 ≠ 0) (h1 : σ 1 ≠ 0) (h2 : σ 2 ≠ 0)
    (h01 : σ 0 + σ 1 ≠ 0) (h12 : σ 1 + σ 2 ≠ 0) (h012 : σ 0 + σ 1 + σ 2 ≠ 0)
    (μ : Fin 5) :
    stageOrderErrorVec vsSdimsimOrderFour 1 σ μ = 0 := by
  rcases μ with ⟨_ | _ | m, hμ⟩
  · ext i; fin_cases i <;>
      (simp only [stageOrderErrorVec_zero_apply, Matrix.one_apply, Fin.sum_univ_succ,
          Fin.sum_univ_zero, vsSdimsimOrderFour_U_apply, Pi.zero_apply]
       unfold ord4U; norm_num) <;>
      dsimp only [ord4u21, ord4u22, ord4u23, ord4u24, ord4u31, ord4u32, ord4u33, ord4u34,
        ord4u41, ord4u42, ord4u43, ord4u44, ord4D] <;>
      field_simp [h0, h1, h2, h01, h12, h012] <;> ring
  · ext i; fin_cases i <;>
      (simp only [zero_add, stageOrderErrorVec_one_apply, Matrix.one_apply, Finset.sum_filter,
          Fin.sum_univ_succ, Fin.sum_univ_zero, vsSdimsimOrderFour_c_apply,
          vsSdimsimOrderFour_A_apply, vsSdimsimOrderFour_U_apply, Pi.zero_apply]
       unfold ord4c ord4A ord4U; norm_num) <;>
      dsimp only [ord4a21, ord4a31, ord4a41, ord4u22, ord4u23, ord4u24, ord4u32, ord4u33,
        ord4u34, ord4u42, ord4u43, ord4u44, ord4D] <;>
      field_simp [h0, h1, h2, h01, h12, h012] <;> ring
  · have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    ext i; rcases hm with rfl | rfl | rfl <;> fin_cases i <;>
      (simp only [stageOrderErrorVec_add_two_apply, Matrix.one_apply, Finset.sum_filter,
          Fin.sum_univ_succ, Fin.sum_univ_zero, vsSdimsimOrderFour_c_apply,
          vsSdimsimOrderFour_A_apply, vsSdimsimOrderFour_Abar_apply, vsSdimsimOrderFour_U_apply,
          Pi.zero_apply]
       unfold ord4c ord4A ord4Abar ord4U; norm_num [Nat.factorial]) <;>
      dsimp only [ord4u22, ord4u23, ord4u24, ord4u32, ord4u33, ord4u34,
        ord4u42, ord4u43, ord4u44] <;>
      field_simp [h0, h1, h2, h01, h12, h012] <;> ring

private lemma vsSdimsimOrderFour_outputOC (σ : Fin 3 → ℝ) (μ : Fin 5) :
    outputOrderErrorVec vsSdimsimOrderFour 1 σ μ = 0 := by
  rcases μ with ⟨_ | _ | m, hμ⟩
  · ext i; fin_cases i <;>
      (simp only [outputOrderErrorVec_zero_apply, Matrix.one_apply, Fin.sum_univ_succ,
          Fin.sum_univ_zero, vsSdimsimOrderFour_V_apply, Pi.zero_apply]; unfold ord4V; norm_num)
  · ext i; fin_cases i <;>
      (simp only [zero_add, outputOrderErrorVec_one_apply, Matrix.one_apply, Finset.sum_filter,
          Fin.sum_univ_succ, Fin.sum_univ_zero, vsSdimsimOrderFour_B_apply,
          vsSdimsimOrderFour_V_apply, Pi.zero_apply]; unfold ord4B ord4V; norm_num) <;>
      dsimp only [ord4b11, ord4b12, ord4b13, ord4b14, ord4b21, ord4b22, ord4b23, ord4b24,
        ord4b31, ord4b32, ord4b33, ord4b34, ord4b41, ord4b42, ord4b43, ord4b44] <;> ring
  · have hV :
        (∑ j : Fin 4, ord4V j *
          ∑ l ∈ Finset.filter (fun l : Fin (3 + 1) ↦ 1 ≤ (l : ℕ)) Finset.univ,
            (∑ ν ∈ Finset.filter (fun k : Fin 3 ↦ (k : ℕ) < (l : ℕ)) Finset.univ, σ ν) ^
              (m + 2) * (1 : Matrix (Fin 4) (Fin (3 + 1)) ℝ) j l) =
        1 / 4 * σ 0 ^ (m + 2) + 8 / 25 * (σ 0 + σ 1) ^ (m + 2) -
          7 / 100 * (σ 0 + σ 1 + σ 2) ^ (m + 2) := by
      simp only [Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, ord4V]
      norm_num; ring
    have hF (i : Fin 4) :
        (∑ l ∈ Finset.filter (fun l : Fin (3 + 1) ↦ 2 ≤ (l : ℕ)) Finset.univ,
          (∑ ν ∈ Finset.filter (fun k : Fin 3 ↦ (k : ℕ) < (l : ℕ) - 1) Finset.univ, σ ν) ^
            (m + 2) * (1 : Matrix (Fin 4) (Fin (3 + 1)) ℝ) i l) =
        match (i : ℕ) with | 2 => σ 0 ^ (m + 2) | 3 => (σ 0 + σ 1) ^ (m + 2) | _ => 0 := by
      fin_cases i <;>
        · simp only [Matrix.one_apply, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
          norm_num
    have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    ext i
    simp only [outputOrderErrorVec_add_two_apply, vsSdimsimOrderFour_V_apply, hV, hF, Pi.zero_apply]
    rcases hm with rfl | rfl | rfl <;> fin_cases i <;>
      (simp only [Matrix.one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
          vsSdimsimOrderFour_c_apply, vsSdimsimOrderFour_B_apply, vsSdimsimOrderFour_Bbar_apply]
       unfold ord4c ord4B ord4Bbar; norm_num [Nat.factorial]) <;>
      dsimp only [ord4b12, ord4b13, ord4b14, ord4b22, ord4b23, ord4b24,
        ord4b32, ord4b33, ord4b34, ord4b42, ord4b43, ord4b44] <;> ring

/-- `vsSdimsimOrderFour` satisfies the order-$p = 4$ and stage-order-$q = 4$ matrix conditions
`\eqref{OC.Matrix}` with $\beta = I_4$ for every stepsize ratio vector $\sigma = [\sigma_{n,1},
\sigma_{n,2}, \sigma_{n,3}]^T$ with nonvanishing denominators
$\sigma_{n,1}, \sigma_{n,2}, \sigma_{n,3}, \sigma_{n,1} + \sigma_{n,2}, \sigma_{n,2} +
\sigma_{n,3}, \sigma_{n,1} + \sigma_{n,2} + \sigma_{n,3} \ne 0$ (``,
`main.tex:910-1681`). -/
theorem vsSdimsimOrderFour_satisfiesOrderConditions {σ : Fin 3 → ℝ}
    (h0 : σ 0 ≠ 0) (h1 : σ 1 ≠ 0) (h2 : σ 2 ≠ 0)
    (h01 : σ 0 + σ 1 ≠ 0) (h12 : σ 1 + σ 2 ≠ 0) (h012 : σ 0 + σ 1 + σ 2 ≠ 0) :
    vsSdimsimOrderFour.SatisfiesOrderConditions 4 1 σ := by
  rw [VSSDIMSIM.cor_OC_Matrix]
  exact fun μ ↦ ⟨vsSdimsimOrderFour_stageOC h0 h1 h2 h01 h12 h012 μ,
    vsSdimsimOrderFour_outputOC σ μ⟩

/-- At constant stepsize $\sigma = [1, 1, 1]^T$, the principal error constant
$\mathcal{C}_4 = |v_4^T \phi_4(e)|$ of `vsSdimsimOrderFour` equals $3791 / 1620000$
(`main.tex:933`). -/
theorem vsSdimsimOrderFour_principalErrorConst :
    |∑ i : Fin 4,
      vsSdimsimOrderFourWeight i * vsSdimsimOrderFour.lteCoeff 4 1 (fun _ ↦ 1) i| =
      3791 / 1620000 := by
  rw [VSSDIMSIM.lteCoeff_eq_outputOrderErrorVec_succ, show (4 + 1 : ℕ) = 3 + 2 from rfl]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, outputOrderErrorVec_add_two_apply,
    Matrix.one_apply, Finset.sum_filter, vsSdimsimOrderFourWeight_apply,
    vsSdimsimOrderFour_c_apply, vsSdimsimOrderFour_B_apply, vsSdimsimOrderFour_Bbar_apply,
    vsSdimsimOrderFour_V_apply]
  unfold ord4c ord4B ord4Bbar ord4V; norm_num [Nat.factorial]
  unfold ord4b12 ord4b13 ord4b14 ord4b22 ord4b23 ord4b24 ord4b32 ord4b33 ord4b34 ord4b42 ord4b43
    ord4b44; norm_num

/-- Uncorrected order-$4$ tableau using the sign-flipped addition reading of `main.tex:1134-1137`
for $b_{11}(\sigma_n)$ with $+\frac{77}{200}\sigma_{n,2}\sigma_{n,3}$. -/
noncomputable def vsSdimsimOrderFourLiteral : VSSDIMSIM 4 4 3 where
  A σ := Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
  Abar _ := Matrix.of fun i j ↦ ord4Abar i j
  U σ := Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
  B σ := Matrix.of fun i j ↦ ord4BLiteral (σ 0) (σ 1) (σ 2) i j
  Bbar _ := Matrix.of fun _ j ↦ ord4Bbar j
  V _ := Matrix.of fun _ j ↦ ord4V j
  c _ := ord4c

/-- Definitional unfolding of `vsSdimsimOrderFourLiteral`. -/
lemma vsSdimsimOrderFourLiteral_def : vsSdimsimOrderFourLiteral =
    { A := fun σ ↦ Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
      Abar := fun _ ↦ Matrix.of fun i j ↦ ord4Abar i j
      U := fun σ ↦ Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
      B := fun σ ↦ Matrix.of fun i j ↦ ord4BLiteral (σ 0) (σ 1) (σ 2) i j
      Bbar := fun _ ↦ Matrix.of fun _ j ↦ ord4Bbar j
      V := fun _ ↦ Matrix.of fun _ j ↦ ord4V j
      c := fun _ ↦ ord4c } := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.A`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_A_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.A σ i j = ord4A (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_Abar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.Abar σ i j = ord4Abar i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.U`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_U_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.U σ i j = ord4U (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.B`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_B_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.B σ i j = ord4BLiteral (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_Bbar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.Bbar σ i j = ord4Bbar j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourLiteral.V`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_V_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourLiteral.V σ i j = ord4V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderFourLiteral.c`. -/
@[simp, grind =] lemma vsSdimsimOrderFourLiteral_c_apply (σ : Fin 3 → ℝ) (i : Fin 4) :
    vsSdimsimOrderFourLiteral.c σ i = ord4c i := by rfl

/-- Counterexample demonstrating the sign typo in `main.tex:1134-1137`: at constant stepsize
$\sigma = [1, 1, 1]^T$, `vsSdimsimOrderFourLiteral` fails `\eqref{OC.Matrix}` because its $(0, 1)$
output residual equals $1 - 177/100 = -77/100 \ne 0$. -/
theorem vsSdimsimOrderFourLiteral_not_satisfiesOrderConditions :
    ¬ vsSdimsimOrderFourLiteral.SatisfiesOrderConditions 4 1 (fun _ ↦ 1) := by
  rw [VSSDIMSIM.cor_OC_Matrix]; intro h
  have h01 := congr_fun (h ⟨1, by decide⟩).2 0
  rw [outputOrderErrorVec_one_apply] at h01
  simp only [Matrix.one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter,
    vsSdimsimOrderFourLiteral_B_apply, vsSdimsimOrderFourLiteral_V_apply] at h01
  unfold ord4BLiteral ord4B ord4V at h01; norm_num at h01
  unfold ord4b11Literal ord4b12 ord4b13 ord4b14 at h01; norm_num at h01

/-- Uncorrected order-$4$ tableau using the literal-juxtaposition multiplication reading of
`main.tex:1134-1137` for $b_{11}(\sigma_n)$, replacing
$\frac{9}{4}\sigma_{n,1}\sigma_{n,2}^2 - \frac{77}{200}\sigma_{n,2}\sigma_{n,3}$ by
$(\frac{9}{4}\sigma_{n,1}\sigma_{n,2}^2)(\frac{77}{200}\sigma_{n,2}\sigma_{n,3})$. -/
noncomputable def vsSdimsimOrderFourJuxt : VSSDIMSIM 4 4 3 where
  A σ := Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
  Abar _ := Matrix.of fun i j ↦ ord4Abar i j
  U σ := Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
  B σ := Matrix.of fun i j ↦ ord4BJuxt (σ 0) (σ 1) (σ 2) i j
  Bbar _ := Matrix.of fun _ j ↦ ord4Bbar j
  V _ := Matrix.of fun _ j ↦ ord4V j
  c _ := ord4c

/-- Definitional unfolding of `vsSdimsimOrderFourJuxt`. -/
lemma vsSdimsimOrderFourJuxt_def : vsSdimsimOrderFourJuxt =
    { A := fun σ ↦ Matrix.of fun i j ↦ ord4A (σ 0) (σ 1) (σ 2) i j
      Abar := fun _ ↦ Matrix.of fun i j ↦ ord4Abar i j
      U := fun σ ↦ Matrix.of fun i j ↦ ord4U (σ 0) (σ 1) (σ 2) i j
      B := fun σ ↦ Matrix.of fun i j ↦ ord4BJuxt (σ 0) (σ 1) (σ 2) i j
      Bbar := fun _ ↦ Matrix.of fun _ j ↦ ord4Bbar j
      V := fun _ ↦ Matrix.of fun _ j ↦ ord4V j
      c := fun _ ↦ ord4c } := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.A`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_A_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.A σ i j = ord4A (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.Abar`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_Abar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.Abar σ i j = ord4Abar i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.U`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_U_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.U σ i j = ord4U (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.B`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_B_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.B σ i j = ord4BJuxt (σ 0) (σ 1) (σ 2) i j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.Bbar`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_Bbar_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.Bbar σ i j = ord4Bbar j := by rfl

/-- Entrywise evaluation of `vsSdimsimOrderFourJuxt.V`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_V_apply (σ : Fin 3 → ℝ) (i j : Fin 4) :
    vsSdimsimOrderFourJuxt.V σ i j = ord4V j := by rfl

/-- Componentwise evaluation of `vsSdimsimOrderFourJuxt.c`. -/
@[simp, grind =] lemma vsSdimsimOrderFourJuxt_c_apply (σ : Fin 3 → ℝ) (i : Fin 4) :
    vsSdimsimOrderFourJuxt.c σ i = ord4c i := by rfl

/-- Counterexample demonstrating the literal-juxtaposition reading of `main.tex:1134-1137`: at
constant stepsize $\sigma = [1, 1, 1]^T$, `vsSdimsimOrderFourJuxt` fails `\eqref{OC.Matrix}`
because its $(0, 1)$ output residual equals $1 - 1/800 = 799/800 \ne 0$. -/
theorem vsSdimsimOrderFourJuxt_not_satisfiesOrderConditions :
    ¬ vsSdimsimOrderFourJuxt.SatisfiesOrderConditions 4 1 (fun _ ↦ 1) := by
  rw [VSSDIMSIM.cor_OC_Matrix]; intro h
  have h01 := congr_fun (h ⟨1, by decide⟩).2 0
  rw [outputOrderErrorVec_one_apply] at h01
  simp only [Matrix.one_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Finset.sum_filter,
    vsSdimsimOrderFourJuxt_B_apply, vsSdimsimOrderFourJuxt_V_apply] at h01
  unfold ord4BJuxt ord4B ord4V at h01; norm_num at h01
  unfold ord4b11Juxt ord4b12 ord4b13 ord4b14 at h01; norm_num at h01

end Papers.arxiv_2105_05668
