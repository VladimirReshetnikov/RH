import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner

/-! # Natural numbers embedded in the Gaussian rationals

The real numerator at denominator one recovers the original number.
Consequently every positive natural number has a nonzero code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale

open_ipra
open GaussianRationalHorner (qzero represents_congr)
open GaussianReciprocalHorner (numerator_unique)
open GaussianRootAlgebra (equal_refl equal_re re_scale re_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b : PTm n}

theorem natural_point_injective (h : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have eq := numerator_unique (naturalPoint b) _ _ one
    (represents_congr h (equal_refl _) (.eqRefl _) (natural_point_represents a))
    (natural_point_represents b)
  ipra_lc [re_scale,re_one] (equal_re eq)

theorem natural_point_ne_zero (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] neg (naturalPoint a ≐ qzero) := by
  refine .impI ?_
  exact (Common.ne_of_lt ha.wk).impE (natural_point_injective (natural_point_zero.eqTrans Prf.hyp0.eqSymm))

#print axioms natural_point_injective
#print axioms natural_point_ne_zero

end LeanProofs.IPRA.Analysis.GaussianRationalNaturalScale
