import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceSum
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineFactors
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineWordSign

/-! # Matching one signed determinant summand

Both programs use the same word index. Multiply the affine product
by its orientation before comparing the two encoded summands. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open AffineDifference (parameters terms term_at)
open RationalArithmetic (represents)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalRepresentations (scalar_congr represents_multiply)
open RationalScalarDeterminantGaussianEmbedding (signedBody signed_body_at)

theorem word_term {n : ℕ} {Γ : List (Fm PTm n)} (P Q d : PTm 1) (r i y : PTm n)
    (hp : Γ ⊢[PRAAx] integerMatrix (inst1 P y) (inst1 d y))
    (hq : Γ ⊢[PRAAx] integerMatrix (inst1 Q y) (inst1 d y)) :
    Γ ⊢[PRAAx] represents (inst2 signedBody r
      (pairT (line (inst1 P y) (inst1 Q y) (inst1 d y) i) (inst1 d y)))
      ((terms (coeff P d) (coeff Q d) (orientation d)).val r (parameters (inst1 d y) zero i y)) one := by
  refine scalar_congr (signed_body_at _ _ _).eqSymm ?_ (one_mul one)
    (represents_multiply _ _ _ _ _ _ (orientation_at d r y) (word_product P Q d r i y hp hq))
  exact ZT.derive (ZT.toZ_eq (term_at _ _ _ _ _ _ _ _)).symm

#print axioms word_term

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
