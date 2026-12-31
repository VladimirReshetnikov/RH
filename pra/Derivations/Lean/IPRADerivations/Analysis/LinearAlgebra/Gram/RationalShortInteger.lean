import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDeterminantOrder
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Coordinate bounds for integral vectors of small energy

If the inverse metric has diagonal entries at most one, each
coordinate square is bounded by the energy. A coordinate given
by a signed integer therefore lies in the corresponding integer box. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalDeterminantOrder (diagLe diagLe_at)
open RationalDivision (rationalEq_multiply_one_right)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra (identityMat identityMat_at condVal_one isEq_self)
open RationalOrderLaws (le_of_natCode_le)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalSignedInteger (natCode signed_square)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_square_le_energy (H v m i : PTm n)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] diagLe (ratInv H m) (identityMat m) m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (multiply (cell v i zero) (cell v i zero)) (quadForm H v m) := by
  have d := rationalLE_congr (.eqRefl _)
    ((identityMat_at m i i hi hi).eqTrans (condVal_one (isEq_self i))) (diagLe_at hd hi)
  have q := nonneg_num_of_rationalLE_zero (quadForm_nonneg H v m hs hp)
  exact transitive (short_vector_coord_box_bound H v m i hs hp hi)
    (rationalLE_of_rationalEq_right (rationalEq_multiply_one_right _) (multiply_monotone _ _ _ q d))

theorem short_integer_coordinate (H v m i b : PTm n) (z : ZT n)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hd : Γ ⊢[PRAAx] diagLe (ratInv H m) (identityMat m) m)
    (hq : Γ ⊢[PRAAx] rationalLE (quadForm H v m) (natCode (b*b)))
    (hi : Γ ⊢[PRAAx] lt i m) (hz : Γ ⊢[PRAAx] cell v i zero ≐ normalize z one) :
    Γ ⊢[PRAAx] le (IntOrder.zabs z) b := by
  have h := transitive (coordinate_square_le_energy H v m i hs hp hd hi) hq
  have square := (multiply_congr hz hz).eqTrans (signed_square z)
  exact Common.le_of_sq_le (le_of_natCode_le (rationalLE_congr square (.eqRefl _) h))

#print axioms coordinate_square_le_energy
#print axioms short_integer_coordinate

end LeanProofs.IPRA.Analysis.RationalPositiveDefiniteInverse
