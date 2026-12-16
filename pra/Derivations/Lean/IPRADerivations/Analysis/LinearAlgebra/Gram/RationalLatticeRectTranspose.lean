import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # Transpose of a packed rectangular residue -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open GaussianRationalRowIndependence (transpose)
open RationalDualRetraction (integer_transpose)
open RationalMatrixTraceAndProjectors (transpose_matSub transpose_scaleMat)
open RationalLocalOptimalCarry (transpose_congr_matEq)

theorem rectKey_transpose (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (transpose X q t) t q M ≐ rectKey (transpose Y q t) t q M := by
  have d := rectKey_quotient hm ix iy e
  exact rectKey_same hm (integer_transpose ix) (integer_transpose iy) (integer_transpose d.andE₁)
    (matEq_trans (matEq_symm (transpose_matSub X Y q t))
      (matEq_trans (transpose_congr_matEq d.andE₂) (transpose_scaleMat _ _ q t)))

#print axioms rectKey_transpose

end LeanProofs.IPRA.Analysis.RationalLatticeBox
