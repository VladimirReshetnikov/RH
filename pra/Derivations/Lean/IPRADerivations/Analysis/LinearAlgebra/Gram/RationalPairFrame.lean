import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairCases
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingSolution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingAction

/-! # Producing the test estimate from a factored frame map

The determinant bound on the full matrix ensures invertibility.
The last column of the scaled inverse supplies the second scalar
in the difference, with no separate cofactor equation as input.
The solve specifies the scalar itself as well as its norm. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockHermitian isBlockAlgMat)
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (matNeg)
open RationalBorderMetric (nonzero_of_abs)
open RationalDeterminantOrder (diagLe)
open RationalDivision (rationalEq_trans)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algNorm)
open RationalTrailingMinor (full previous solve transfer_image transfer_coordinate)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N F Z W L c d M t R A : PTm n}

def solvedDifference (s : TracePair n) (h N M t : PTm n) :=
  s.difference h N (full s.a M t h) (previous s.E s.a M t h)

theorem of_frame (s : TracePair n) {k b : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (size : Γ ⊢[PRAAx] k*b ≐ pw N h*c)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a (t+one) (t+one) h M)
    (action : Γ ⊢[PRAAx] matEq (matMul F R (s.v*h) (s.v*h) (t*h+h))
      (matMul (hcatMat A (matNeg Z (s.v*h) h) (s.v*h) (t*h) h) M
        (s.v*h) (t*h+h) (t*h+h)) (s.v*h) (t*h+h))
    (row : Γ ⊢[PRAAx] matEq (matMul L R h (s.v*h) (t*h+h))
      (scaleMat (natCode N) (subMat (identityMat (t*h+h)) (t*h) zero h (t*h+h))
        h (t*h+h)) h (t*h+h))
    (minor : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant M ((t+one)*h))) (natCode (k*d)))
    (term : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h (s.solvedDifference h N M t)))
      (natCode (pw c two))) :
    Γ ⊢[PRAAx] s.sizes h N b d := by
  have inv := nonzero_of_abs (Common.one_le_mul _ _ hk hd) minor
  have sol := solve reg.andE₁ hh hm inv
  dsimp only at sol
  ipra_rcases sol as ⟨image,last,norm,_⟩
  exact s.of_vector hh hk size reg herm cap move hl nz (transfer_image action image)
    (transfer_coordinate row last) (rationalEq_trans (abs_congr norm) minor) term

#print axioms of_frame

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
