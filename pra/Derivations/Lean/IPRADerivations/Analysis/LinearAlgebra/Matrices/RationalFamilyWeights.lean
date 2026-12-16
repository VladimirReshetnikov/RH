import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitWeights

/-! # Natural weights of a family of square matrices

The diagonal of the cross Gram matrix supplies the squared norms.
Use one common denominator for the family. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixTraceAndProjectors (diagSumBody)
open RationalMetricTraceInequalities (hsNormSq)
open RationalClearedSums (weights params cleared clears_at)
open RationalFiniteSum (denominator denominator_positive)
open RationalSymmetricFactorization (symmetric positivePivots)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squares := weights diagSumBody

def scaleOf (Y : PTm 2) (H s N y : PTm n) :=
  denominator diagSumBody N (cross Y Y H H s N y y)

def squareData (Y : PTm 2) (H s N y : PTm n) :=
  params diagSumBody N (cross Y Y H H s N y y)

ipra_subst scaleOf [RationalFiniteSum.subst_denominator]
ipra_subst squareData [RationalClearedSums.subst_params]

theorem scale_positive (Y : PTm 2) (H s N y : PTm n) :
    Γ ⊢[PRAAx] le one (scaleOf Y H s N y) :=
  denominator_positive _ _ _

theorem square_at (Y : PTm 2) (y : PTm n) {H s N i : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (scaleOf Y H s N y))
      (hsNormSq H H (inst2 Y i y) s s)) (natCode (inst2 squares i (squareData Y H s N y))) := by
  have row := cleared _ _ _ (mass_rows Y N y hs hp hs hp)
  refine rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) ?_)) (clears_at row hi)
  rw [RationalMatrixTraceAndProjectors.inst2_diagSumBody]
  exact (cross_at Y Y H H s y y hi hi).eqSymm

#print axioms square_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
