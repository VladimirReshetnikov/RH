import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks

/-! # Two by two blocks of signed integers

All four identities in a matrix inverse can be checked on signed
terms. No division in the rational scalar language is involved. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Analysis.RationalSignedBlock

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (blocks dot product_inverse product_row)
open RationalBlockTriangular (zeroMat matAdd_congr_matEq matEq_hcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integer_hcat integer_stack)
open RationalIntegerNormalization (integerCode)
open RationalMatrixAlgebra
open RationalSignedInteger (code_dot normalize_one)
open RationalSingleBlock

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a b c d e f g h x y : ZT n}

def entry (a : ZT n) := single (integerCode a)
def row (a b : ZT n) := hcatMat (entry a) (entry b) one one one
def square (a b c d : ZT n) := blocks (entry a) (entry b) (entry c) (entry d) one one one one

theorem integral (a b c d : ZT n) : Γ ⊢[PRAAx] integerMatrix (square a b c d) (one+one) :=
  integer_stack _ _ one one (integer_hcat (single_integer a) (single_integer b))
    (integer_hcat (single_integer c) (single_integer d))

theorem dot_eq (eq : Γ ⊢[PRAAx] ZT.eq (a*c+b*d) x) :
    Γ ⊢[PRAAx] matEq (dot (entry a) (entry b) (entry c) (entry d) one one one one)
      (entry x) one one :=
  matEq_trans (matAdd_congr_matEq (single_mul _ _) (single_mul _ _))
    (matEq_trans (single_add _ _) (single_congr (rationalEq_of_eq (code_dot eq))))

theorem entry_one : Γ ⊢[PRAAx] matEq (entry (ZT.ofNat one)) (identityMat one) one one :=
  matEq_trans (single_congr (rationalEq_of_eq (normalize_one _).eqSymm)) single_one

theorem entry_zero : Γ ⊢[PRAAx] matEq (entry (ZT.ofNat zero)) (zeroMat one one) one one :=
  matEq_trans (single_congr (rationalEq_of_eq (normalize_one _).eqSymm)) single_zero

theorem inverse (tl : Γ ⊢[PRAAx] ZT.eq (a*e+b*g) (ZT.ofNat one))
    (tr : Γ ⊢[PRAAx] ZT.eq (a*f+b*h) (ZT.ofNat zero))
    (bl : Γ ⊢[PRAAx] ZT.eq (c*e+d*g) (ZT.ofNat zero))
    (br : Γ ⊢[PRAAx] ZT.eq (c*f+d*h) (ZT.ofNat one)) :
    Γ ⊢[PRAAx] matEq (matMul (square a b c d) (square e f g h) (one+one) (one+one) (one+one))
      (identityMat (one+one)) (one+one) (one+one) :=
  product_inverse _ _ _ _ _ _ _ _ one one one one
    (matEq_trans (dot_eq tl) entry_one) (matEq_trans (dot_eq tr) entry_zero)
    (matEq_trans (dot_eq bl) entry_zero) (matEq_trans (dot_eq br) entry_one)

theorem row_eq (left : Γ ⊢[PRAAx] ZT.eq (a*c+b*e) x)
    (right : Γ ⊢[PRAAx] ZT.eq (a*d+b*f) y) :
    Γ ⊢[PRAAx] matEq (matMul (row a b) (square c d e f) one (one+one) (one+one))
      (row x y) one (one+one) :=
  matEq_trans (product_row _ _ _ _ _ _ one one one one one)
    (matEq_hcatMat (dot_eq left) (dot_eq right))

#print axioms integral
#print axioms inverse
#print axioms row_eq

end LeanProofs.IPRA.Analysis.RationalSignedBlock
