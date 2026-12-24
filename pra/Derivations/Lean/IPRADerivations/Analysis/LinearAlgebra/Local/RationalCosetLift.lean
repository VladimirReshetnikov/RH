import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeLabel

/-! # Integral coordinates for differences of columns with equal lattice labels

Retain the final column of the label computation in the original basis.
When two labels agree, subtracting these columns gives the coordinates
of their difference. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight subst_weight adj subst_adj integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y : PTm n}

def lift (A d X : PTm n) :=
  matMul (coordinates A d) (sndT (state (adj A d) d (weight A d) X d)) d d one

ipra_subst lift [subst_matMul,subst_coordinates,subst_sndT,subst_state,subst_adj,subst_weight]

theorem lift_integer (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (lift A d X) d one :=
  integer_mul (factors ia nz).andE₁
    (finish (M := weight A d) (integral ia nz) nz ix ix).andE₂.andE₁.andE₂

theorem lift_difference (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (e : Γ ⊢[PRAAx] code A d X ≐ code A d Y) :
    Γ ⊢[PRAAx] matEq (matSub X Y d one)
      (matMul A (matSub (lift A d X) (lift A d Y) d one) d d one) d one :=
  matEq_trans (collision ia nz ix iy e).andE₂
    (matMul_congr_right A d d one (matMul_sub_right (coordinates A d) _ _ d d one))

#print axioms subst_lift
#print axioms lift_integer
#print axioms lift_difference

end LeanProofs.IPRA.Analysis.RationalCosetCode
