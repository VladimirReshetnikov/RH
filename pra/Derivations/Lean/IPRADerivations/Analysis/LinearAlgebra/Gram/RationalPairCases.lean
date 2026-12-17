import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairCoordinate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairLine
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairMinors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairProportional
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoordinateCofactor

/-! # Test estimates from the action of a square isometry

A single vector with prescribed image and last coordinate gives
the relation between consecutive minors. If the inverse image of
the coordinate summand lies on the same line, the restricted
isometry instead gives a unit coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockAlgebraDeterminant (isBlockHermitian isBlockAlgMat)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (abs_natCode)
open RationalDeterminantPrimeIntegral (power_natCode)
open RationalDivision (rationalEq_of_eq)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalBlockTriangular (matNeg)
open RationalDeterminantOrder (diagLe)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalMatrixAlgebra
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests
open RationalStarAlgebraTraceForm (algNorm algCoords regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N F Z W L X δ ε c d : PTm n}

theorem coordinate (s : TracePair n)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L) :
    let U := matMul L W h (s.v*h) h
    Γ ⊢[PRAAx] matEq U (regRep s.E h (algCoords U s.a h)) h h := by
  unfold regular at reg
  ipra_rcases reg as ⟨field,_,_,_,_,hy,_⟩
  exact pair_coordinate field.andE₁.andE₁ hy hl move.andE₁

theorem of_vector (s : TracePair n) {k b : PTm n}
    (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (size : Γ ⊢[PRAAx] k*b ≐ pw N h*c)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (action : Γ ⊢[PRAAx] matEq (matMul F X (s.v*h) (s.v*h) one)
      (matNeg (matMul Z δ (s.v*h) h one) (s.v*h) one) (s.v*h) one)
    (last : Γ ⊢[PRAAx] matEq (matMul L X h (s.v*h) one) (scaleMat (natCode N) ε h one) h one)
    (minor : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h δ)) (natCode (k*d)))
    (term : Γ ⊢[PRAAx] rationalEq (scalarAbs (algNorm s.E h (s.difference h N δ ε)))
      (natCode (pw c two))) :
    Γ ⊢[PRAAx] s.sizes h N b d := by
  have coord := s.coordinate reg move hl
  have inv := isometry_nonzero nz move.andE₂.andE₁
  have eq := coordinate_cofactor inv move.andE₂.andE₂.andE₁ coord action last
  exact s.of_consecutive hh hk size reg herm cap (s.isometry_entries reg move coord) eq minor term

theorem scale_nonsingular {T : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h)) :
    Γ ⊢[PRAAx] nonzero (determinant (scaleMat (natCode N) T h h) h) := by
  have big := nonzero_of_abs (pw_one_le hn h) (abs_natCode _)
  have power := nonzero_of_rationalEq big (rationalEq_of_eq (power_natCode N h))
  exact nonzero_of_rationalEq ((nonzero_multiply_iff _ _).iffMpr (.andI power nz))
    (determinant_scaleMat _ _ _)

theorem of_invariant {A : PTm n} (s : TracePair n) (d : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hn : Γ ⊢[PRAAx] le one N)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (herm : Γ ⊢[PRAAx] isBlockHermitian s.E s.a s.C s.v h s.G)
    (cap : Γ ⊢[PRAAx] diagLe (ratInv (s.trace h) h) (identityMat h) h)
    (move : Γ ⊢[PRAAx] s.motion H h N F Z W L)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a one s.v h L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (s.v*h)))
    (invariant : Γ ⊢[PRAAx] matEq (matMul L F h (s.v*h) (s.v*h)) (matMul A L h h (s.v*h)) h (s.v*h)) :
    Γ ⊢[PRAAx] s.sizes h N zero d := by
  have coord := s.coordinate reg move hl
  have cells := s.isometry_entries reg move coord
  dsimp only [motion] at move
  ipra_rcases move as ⟨_,iso,image,row,unit⟩
  have vals := pair_isometry iso image row unit coord
  have rows := matEq_trans (pair_action iso image row)
    (matEq_trans (matMul_congr_right _ h h (s.v*h) invariant)
      (matEq_symm (matMul_assoc _ A L h h h (s.v*h))))
  have line := pair_line nz row (scale_nonsingular hn reg.andE₂.andE₂.andE₁) unit rows
  have eq := matEq_trans line (matMul_congr_right _ _ _ _ coord)
  have small := pair_proportional hn vals.andE₁ vals.andE₂.andE₂ eq
  exact s.of_unit d hh reg herm cap cells
    (star_isometry reg.andE₂.andE₁ reg.andE₂.andE₂.andE₁ small)

#print axioms of_vector
#print axioms of_invariant

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
