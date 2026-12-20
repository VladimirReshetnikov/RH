import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Polynomials.Translation.ChartWeights
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # Exponential coefficients under the substitution `z = (4 + v)/8`

For Gaussian rational `a`, the summand of degree `j + l` contributing
to the coefficient of `v^j` in `exp(a z)` is

`(a^(j+l) / (j+l)!) · C(j+l,j) 4^l / 8^(j+l) = (1/8^j) · (a^j / j!) · ((a/2)^l / l!)`.

`term_identity` proves this finite identity without a convergence assumption.
The same natural denominator factor appears in the binomial expansion of `z^e`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.KernelNodesTerm

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_power subst_radiusPoint)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_add power_product qmul_shuffle swap_last)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianScalarExponentialDiagonal (coefficient)
open ChartWeights (chartNumerator numerator_of_le denominator_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Halving -/

/-- `a/2`. -/
def halfPoint (a : PTm n) : PTm n := qmul (radiusPoint one two) a
ipra_subst halfPoint [subst_qmul,subst_radiusPoint]

theorem inverse_factorial_radius (e : PTm n) : inverseFactorial e = radiusPoint one (fact e) := rfl

/-- `(a/2)^l = a^l / 2^l`. -/
theorem half_power (a l : PTm n) :
    Γ ⊢[PRAAx] power (halfPoint a) l ≐ qmul (radiusPoint one (pw two l)) (power a l) := by
  ipra_rw [power_product, radius_power one two l Common.one_le_two, pw_base_one l]

/-! ### The scalar identity -/

/-- `C(j+l,j) ≥ 1`. -/
theorem binom_positive (j l : PTm n) : Γ ⊢[PRAAx] le one (binom (j+l) j) :=
  .orE (zero_or_succ (binom (j+l) j))
    (lt_irrefl zero _ (lt_congr (.eqRefl _) ((binom_eq (le_add_right j l)).eqTrans (mul_eq_zero_of_right Prf.hyp0))
      (factorial_positive (Γ := Γ) (j+l)).wk))
    (le_of_eq_add (d := pred (binom (j+l) j)) (Prf.hyp0.eqTrans (by ipra_ring)))

/-- The numerator `C(j+l,j) 4^l`. -/
theorem numerator_read (j l : PTm n) :
    Γ ⊢[PRAAx] chartNumerator (j+l) j ≐ binom (j+l) j*pw (num 4) l := by
  refine (numerator_of_le (j+l) j (le_add_right j l)).eqTrans ?_
  ipra_rw [add_monus' l j]

/-- `(j+l)! 8^(j+l) = (8^j (j! (l! 2^l))) · C(j+l,j) 4^l`. -/
theorem denominator_split (j l : PTm n) :
    Γ ⊢[PRAAx] fact (j+l)*pw (num 8) (j+l) ≐
      (pw (num 8) j*(fact j*(fact l*pw two l)))*chartNumerator (j+l) j := by
  have h := denominator_factor (Γ := Γ) (j+l) j (le_add_right j l)
  ipra_rw [add_monus' l j] at h using [fact]
  exact h

export GaussianNaturalFraction (radius_rescale)

/-- `(1/(j+l)!) · C(j+l,j) 4^l/8^(j+l) = (1/8^j) (1/j!) (1/l!) (1/2^l)`. -/
theorem scalar_identity (j l : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (fact (j+l))) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      qmul (radiusPoint one (pw (num 8) j))
        (qmul (radiusPoint one (fact j)) (qmul (radiusPoint one (fact l)) (radiusPoint one (pw two l)))) := by
  have p8 : Γ ⊢[PRAAx] le one (pw (num 8) (j+l)) := by ipra_pow_le
  have p8j : Γ ⊢[PRAAx] le one (pw (num 8) j) := by ipra_pow_le
  have p2 : Γ ⊢[PRAAx] le one (pw two l) := by ipra_pow_le
  ipra_gauss_eq with [factorial_positive (j+l), factorial_positive j, factorial_positive l,
    p8, p8j, p2, denominator_split j l] using [radiusPoint, radiusNumerator]

/-! ### The summand -/

/-- `(a^(j+l)/(j+l)!) · P(j+l,j) = (1/8^j) · (a^j/j!) · ((a/2)^l/l!)`. -/
theorem term_identity (a j l : PTm n) :
    Γ ⊢[PRAAx] qmul (coefficient a (j+l)) (radiusPoint (chartNumerator (j+l) j) (pw (num 8) (j+l))) ≐
      qmul (radiusPoint one (pw (num 8) j)) (qmul (coefficient a j) (coefficient (halfPoint a) l)) :=
  ((qmul_congr (qmul_congr (.eqRefl _) (power_add a j l)) (.eqRefl _)).eqTrans
    ((swap_last _ _ _).eqTrans (qmul_congr (scalar_identity j l) (.eqRefl _)))).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _)
        ((qmul_congr (.eqRefl _) (half_power a l)).eqTrans (qmul_associative _ _ _).eqSymm))).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_shuffle _ _ _ _)).eqTrans (qmul_associative _ _ _).eqSymm)).eqSymm

#print axioms term_identity

end LeanProofs.IPRA.Analysis.KernelNodesTerm
