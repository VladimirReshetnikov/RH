import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderEmbedding

/-! # Uniform error for restrictions to the original order

An exact comparison on the original basis suffices. The inverse basis
only enters the error through a fixed entry bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCosetCode (factorMatrix)
open RationalDivision (subtract subtract_congr multiply_rationalEq_congr rationalEq_refl)
open RationalEntryHeight (height)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerRounding (roundedRow rounded_read)
open RationalMatrixAlgebra (matMul_inverse_pair_left)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalRowObservation (read)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {I R h k w : PTm 1}

def OrderProgram.restrictionBudget (p : OrderProgram) (I h : PTm 1) :=
  p.d * (p.denom * succ (height (factorMatrix p.basis I p.d h) p.d h))

theorem OrderProgram.read_bound (Q : PTm 1)
    (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (hk : Γ ⊢[PRAAx] lt k h) (value : Γ ⊢[PRAAx] rationalEq (read R I p.d h k) w) :
    Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) w)
      (multiply (natCode p.denom) (read (roundedRow R p.basis p.d Q p.denom)
        (factorMatrix p.basis I p.d h) p.d h k)))) (p.restrictionBudget I h) one := by
  have nz := (OrderProgram.basis_data (p := p) ord).andE₂.andE₁
  have fac := matMul_inverse_pair_left I h (ratInv_mul_right p.basis p.d nz)
  have eq := multiply_rationalEq_congr (rationalEq_refl (natCode Q)) value
  exact bound_congr (embed_congr (subtract_congr eq (.eqRefl _))) (.eqRefl _) (.eqRefl _)
    (rounded_read R Q (classDenominator_pos p.d p.D) fac hk)

#print axioms OrderProgram.read_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
