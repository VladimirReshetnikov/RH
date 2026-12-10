import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationCentre
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusSumDistance

/-!
# A bound of the mass of a list of complex weights

The window side of the vertical chain (`VerticalWindowHalf`, `VerticalWindowFamily`) bounds a sum
over the nodes by (number of nodes)·(largest weight): the cap through
`GaussianUniformFiniteSumBound.uniform_sum_bound` and the change of centre through
`GaussianRationalRiemannRefinement.sum_distance`, both with one radius for every node. Here the
format that replaces it is fixed.

## The format

The modulus of a Gaussian rational is not a term, so the mass `Σ_{i<N} |w_i(y)|` is not a term
either. It is bounded through a majorant: a program `m` of `(node, datum)` whose values `m_i(z)` are
nonnegative reals with `|w_i(y)| ≤ m_i(z)` (`GaussianPositiveRadiusFiniteSum.boundBy`, the format of
`VerticalDominationCentre`), and a bound of the actual finite sum `Σ_{i<N} m_i(z)`:

  `massBounded w m N y z Mn Md`:
      for every `i < N`: `boundBy (w_i(y)) (m_i(z))`,   and   `|Σ_{i<N} m_i(z)| ≤ Mn/Md`.

The majorant is read at its own datum `z`: for the weights `w_i(t,x) = W_i(x)·λ_i(x)^t` of the
stage `t` with nonnegative real `W_i` the majorant is `c·W_i(x)`, i.e. the program
`GaussianRationalFiniteSum.multiplyBody W` at the datum `(c, x)` (`VerticalMassCentre`). Since the
`m_i(z)` are nonnegative reals, `|Σ_i m_i(z)| = Σ_i m_i(z)`; no node count occurs.

## Results

* `mass_rows`, `mass_total`, `mass_row_at`: the two parts of `massBounded`;
* `mass_mono`: a larger bound `Mn'/Md'`;
* `mass_scaled_sum`: **the weighted finite-sum estimate.** If for every `i < N`
  `boundBy (f_i(x)) ((C/D)·m_i(z))` and `|Σ_{i<N} m_i(z)| ≤ Mn/Md`, then
  `|Σ_{i<N} f_i(x)| ≤ C·Mn/(D·Md)`. With `f_i = w_i·u_i`, `|u_i| ≤ C/D`
  (`scaled_row`) this is `|Σ w_i·u_i| ≤ (Σ m_i)·max|u_i|`;
* `mass_scaled_distance`: the same for the distance of two sums: if for every `i < N`
  `boundBy (f_i(x) − g_i(y)) ((C/D)·m_i(z))`, then
  `|Σ_{i<N} f_i(x) − Σ_{i<N} g_i(y)| ≤ C·Mn/(D·Md)`;
* `scaled_row`: `boundBy w r` and `|μ| ≤ C/D` give the row
  `boundBy (w·μ) (multiplyBody m at (C/D, z))` when `r` is `m_i(z)`.

Not proved here (named hypotheses): `1 ≤ D`, `1 ≤ Md`, the rows and the bound of the sum of the
majorant. That a list of nonnegative real weights is its own majorant is used only in the form
`c·W_i` (a product with a nonnegative real constant is canonical, a raw weight need not be); the
statement `massBounded w w N y y Mn Md` for canonical nonnegative `w_i` is not stated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFormat

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveRadiusFiniteSum (boundBy rowBounds subst_rowBounds row_at sum_bound)
open GaussianPositiveRadiusSumDistance (scaled_bound rowDistances sum_distance_bound)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product)
open VerticalDominationCentre (dominated_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The format -/

/-- **A bound of the mass of the weights** `w_i(y)`, `i < N`, through the majorant `m_i(z)`:
`boundBy (w_i(y)) (m_i(z))` for `i < N`, and `|Σ_{i<N} m_i(z)| ≤ Mn/Md`. -/
def massBounded (w m : PTm 2) (N y z Mn Md : PTm n) : Fm PTm n :=
  rowBounds w m N y z ⋏ bounded (sum m N z) Mn Md

ipra_subst massBounded

theorem mass_rows (w m : PTm 2) (N y z Mn Md : PTm n)
    (h : Γ ⊢[PRAAx] massBounded w m N y z Mn Md) : Γ ⊢[PRAAx] rowBounds w m N y z := h.andE₁

theorem mass_total (w m : PTm 2) (N y z Mn Md : PTm n)
    (h : Γ ⊢[PRAAx] massBounded w m N y z Mn Md) : Γ ⊢[PRAAx] bounded (sum m N z) Mn Md := h.andE₂

theorem mass_row_at (w m : PTm 2) (N y z Mn Md i : PTm n)
    (h : Γ ⊢[PRAAx] massBounded w m N y z Mn Md) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] boundBy (inst2 w i y) (inst2 m i z) := row_at w m N y z i h.andE₁ hi

/-- A bound of the mass is a bound with every larger radius. -/
theorem mass_mono (w m : PTm 2) (N y z Mn Md Mn' Md' : PTm n)
    (hMd : Γ ⊢[PRAAx] le one Md) (hMd' : Γ ⊢[PRAAx] le one Md')
    (hle : Γ ⊢[PRAAx] le (Mn*Md') (Mn'*Md))
    (h : Γ ⊢[PRAAx] massBounded w m N y z Mn Md) : Γ ⊢[PRAAx] massBounded w m N y z Mn' Md' :=
  .andI h.andE₁ (bounded_radius_mono _ _ _ _ _ hMd hMd' hle h.andE₂)

/-! ### Rows scaled by a bounded factor -/

/-- One row: `boundBy w r`, `r ≐ m_i(z)` and `|μ| ≤ C/D` give
`boundBy (w·μ) ((C/D)·m_i(z))`, the comparator in the form of `multiplyBody m` at `(C/D, z)`. -/
theorem scaled_row (m : PTm 2) (w μ C D i z : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] boundBy w (inst2 m i z)) (hμ : Γ ⊢[PRAAx] bounded μ C D) :
    Γ ⊢[PRAAx] boundBy (qmul w μ) (inst2 (multiplyBody m) i (pairT (radiusPoint C D) z)) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (multiply_body_at m _ i z).eqSymm
    (scaled_bound w μ _ C D hD hw hμ)

/-! ### The weighted estimates -/

/-- **The weighted finite-sum estimate**: rows `boundBy (f_i(x)) ((C/D)·m_i(z))`, `i < N`, and
`|Σ_{i<N} m_i(z)| ≤ Mn/Md` give `|Σ_{i<N} f_i(x)| ≤ C·Mn/(D·Md)`. -/
theorem mass_scaled_sum (f m : PTm 2) (N x z C D Mn Md : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hMd : Γ ⊢[PRAAx] le one Md)
    (rows : Γ ⊢[PRAAx] rowBounds f (multiplyBody m) N x (pairT (radiusPoint C D) z))
    (total : Γ ⊢[PRAAx] bounded (sum m N z) Mn Md) :
    Γ ⊢[PRAAx] bounded (sum f N x) (C*Mn) (D*Md) :=
  dominated_radius _ _ _ _
    (GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply m _ N z)
      (sum_bound _ _ N _ _ rows))
    (qmul_canonical _ _) (by ipra_pos)
    (bounded_product _ _ C D Mn Md hD hMd (radius_bounded C D hD) total)

/-- **The weighted estimate of the distance of two finite sums**: rows
`boundBy (f_i(x) − g_i(y)) ((C/D)·m_i(z))`, `i < N`, and `|Σ_{i<N} m_i(z)| ≤ Mn/Md` give
`|Σ_{i<N} f_i(x) − Σ_{i<N} g_i(y)| ≤ C·Mn/(D·Md)`. -/
theorem mass_scaled_distance (f g m : PTm 2) (N x y z C D Mn Md : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hMd : Γ ⊢[PRAAx] le one Md)
    (rows : Γ ⊢[PRAAx] rowDistances f g (multiplyBody m) N x y (pairT (radiusPoint C D) z))
    (total : Γ ⊢[PRAAx] bounded (sum m N z) Mn Md) :
    Γ ⊢[PRAAx] distanceBounded (sum f N x) (sum g N y) (C*Mn) (D*Md) :=
  dominated_radius (qsub (sum f N x) (sum g N y)) _ _ _
    (GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (sum_multiply m _ N z)
      (sum_distance_bound _ _ _ N _ _ _ rows))
    (qmul_canonical _ _) (by ipra_pos)
    (bounded_product _ _ C D Mn Md hD hMd (radius_bounded C D hD) total)

#print axioms mass_mono
#print axioms mass_scaled_sum
#print axioms mass_scaled_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalMassFormat
