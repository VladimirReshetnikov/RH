import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner

/-!
# The terms of the truncated exponential at a scaled argument

Notation of `GaussianScalarExponentialDiagonal`: `coefficient q e = (1/e!)·q^e`, the term of
degree `e` of the truncated exponential `E_K(q) = ∑_{e ≤ K} q^e/e!`; `qmul`, `power` are the product
and the power of Gaussian rationals.

## Results

* `qmul_left_commutative`: `p·(q·r) ≐ q·(p·r)`;
* `qmul_interchange`: `(w·μ)·(ν·c) ≐ (w·c)·(μ·ν)`;
* `scaled_coefficient`: **`coefficient (v·b) j ≐ v^j·coefficient b j`**: the term of degree `j` at
  the argument `v·b` is `v^j` times the term at `b`;
* `scaled_term`: `(w·μ)·coefficient (v·b) j ≐ (w·coefficient b j)·(μ·v^j)`: a weighted term at a
  scaled argument is the weighted term at the original argument times one scalar factor.

Equations between Gaussian rational terms; no hypothesis.

Not proved here: no bound is stated. The estimate `|μ·v^j| ≤ C/D` that turns `scaled_term` into a
domination by the term at `b` is the caller's.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarExponentialScaling

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialDiagonal (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `p·(q·r) ≐ q·(p·r)`. -/
theorem qmul_left_commutative (p q r : PTm n) :
    Γ ⊢[PRAAx] qmul p (qmul q r) ≐ qmul q (qmul p r) :=
  (qmul_associative p q r).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative p q) (.eqRefl r)).eqTrans (qmul_associative q p r))

/-- `(w·μ)·(ν·c) ≐ (w·c)·(μ·ν)`. -/
theorem qmul_interchange (w μ ν c : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul w μ) (qmul ν c) ≐ qmul (qmul w c) (qmul μ ν) :=
  (qmul_associative w μ (qmul ν c)).eqTrans
    ((qmul_congr (.eqRefl w)
      ((qmul_associative μ ν c).eqSymm.eqTrans (qmul_commutative (qmul μ ν) c))).eqTrans
      (qmul_associative w c (qmul μ ν)).eqSymm)

/-- **The term of degree `j` at the argument `v·b`** is `v^j` times the term at `b`. -/
theorem scaled_coefficient (v b j : PTm n) :
    Γ ⊢[PRAAx] coefficient (qmul v b) j ≐ qmul (power v j) (coefficient b j) := by
  unfold coefficient
  exact (qmul_congr (.eqRefl _) (power_product v b j)).eqTrans (qmul_left_commutative _ _ _)

/-- A weighted term at a scaled argument:
`(w·μ)·coefficient (v·b) j ≐ (w·coefficient b j)·(μ·v^j)`. -/
theorem scaled_term (w μ v b j : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul w μ) (coefficient (qmul v b) j) ≐
      qmul (qmul w (coefficient b j)) (qmul μ (power v j)) :=
  (qmul_congr (.eqRefl _) (scaled_coefficient v b j)).eqTrans
    (qmul_interchange w μ (power v j) (coefficient b j))

#print axioms scaled_coefficient
#print axioms scaled_term

end LeanProofs.IPRA.Analysis.GaussianScalarExponentialScaling
