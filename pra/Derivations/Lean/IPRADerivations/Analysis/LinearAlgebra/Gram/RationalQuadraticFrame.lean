import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoGram

/-! # A six-row dual frame from a four-square representation -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open GaussianRationalSyntheticBounds (natCode_congr)
open RationalBlockMatrices (vcatMat)
open RationalMatrixTraceAndProjectors (metricGram)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add multiply negative subst_negative)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra
open RationalTwoByTwo

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {c x y z t : PTm n}

def leg (x y : PTm n) := square (natCode x) scalarZero (natCode y) scalarZero

def corner : PTm n := square scalarOne (negative scalarOne) scalarZero scalarOne

def frame (x y z t : PTm n) :=
  vcatMat (vcatMat (leg x y) (leg z t) two two two) corner (two+two) two two

def firstOnly (r : PTm n) := square (natCode r) scalarZero scalarZero scalarZero

theorem leg_gram (x y : PTm n) :
    Γ ⊢[PRAAx] matEq (gram (leg x y) two two) (firstOnly (x*x+y*y)) two two := by
  unfold leg firstOnly
  apply gram_square <;> unfold dot <;> ipra_natcode

theorem corner_gram :
    Γ ⊢[PRAAx] matEq (gram (corner : PTm n) two two)
      (square scalarOne (negative scalarOne) (negative scalarOne) (natCode two)) two two := by
  unfold corner
  apply gram_square <;> unfold dot <;> ipra_natcode

theorem frame_gram (repr : Γ ⊢[PRAAx] x*x+y*y+(z*z+t*t)+one ≐ two*c) :
    let r := two+two+two
    Γ ⊢[PRAAx] matEq (metricGram (identityMat r) (frame x y z t) r two) (adjugate c) two two := by
  intro r
  have lengths : Γ ⊢[PRAAx] matEq (gram (vcatMat (leg x y) (leg z t) two two two) (two+two) two)
      (firstOnly (x*x+y*y+(z*z+t*t))) two two := by
    refine matEq_trans (stack (leg_gram x y) (leg_gram z t)) ?_
    unfold firstOnly
    apply sum_square <;> ipra_natcode
  refine matEq_trans (matMul_congr_left _ _ _ _ (matMul_id_right _ _ _))
    (matEq_trans (stack lengths corner_gram) ?_)
  unfold firstOnly adjugate
  apply sum_square
  · exact Prf.eqTrans (by ipra_natcode) (natCode_congr repr)
  · ipra_natcode
  · ipra_natcode
  · ipra_natcode

#print axioms frame_gram

end LeanProofs.IPRA.Analysis.RationalQuadratic
