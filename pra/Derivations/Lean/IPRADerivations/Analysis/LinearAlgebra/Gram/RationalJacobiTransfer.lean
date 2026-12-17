import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiLimit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors

/-! # Transfer a cleared determinant identity to a square Gram factor

Equal rational values can have different stored numerators.
Cross multiplication transports the exact identity before we cancel
the auxiliary index and extract an inverse of the column matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open GaussianRationalL1 (scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared)
open PairedDiscriminants (magnitude subst_magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq denominator_positive eq_le)
open RationalDivision (rationalEq_symm)
open RationalGramFactors (disc subst_disc)
open RationalMetricPairing (isometry_nonzero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalRepresentations (represents_self)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y A B m b H L V d I z M Δ l : PTm n}

theorem transfer_cleared (eq : Γ ⊢[PRAAx] rationalEq x y)
    (raw : Γ ⊢[PRAAx] A*magnitude x ≐ B*denominatorOf x) :
    Γ ⊢[PRAAx] A*magnitude y ≐ B*denominatorOf y := by
  have rx := scalar_abs_represents (Γ := Γ) x _ _ (represents_self x)
  have ry := scalar_abs_represents (Γ := Γ) y _ _ (represents_self y)
  have same := abs_congr eq
  have cross : Γ ⊢[PRAAx] magnitude x*denominatorOf y ≐ magnitude y*denominatorOf x :=
    le_antisymm (le_congr (mul_comm _ _) (.eqRefl _) (comparison_to_cleared _ _ _ _ _ _ rx ry (eq_le same)))
      (le_congr (mul_comm _ _) (.eqRefl _) (comparison_to_cleared _ _ _ _ _ _ ry rx (eq_le (rationalEq_symm same))))
  apply Common.mul_cancel_eq (Common.pos_of_one_le (denominator_positive x))
  exact Prf.eqTrans (by ipra_ring) ((congrMul (.eqRefl A) cross.eqSymm).eqTrans
    (Prf.eqTrans (by ipra_ring) ((congrMul raw (.eqRefl (denominatorOf y))).eqTrans (by ipra_ring))))

theorem gram_limit (size : Γ ⊢[PRAAx] m ≐ b)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one Δ) (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] rationalEq x (disc H (matMul L V b d m) b m))
    (raw : Γ ⊢[PRAAx] pw (I*z) two*magnitude x ≐ pw M two*pw Δ l*denominatorOf x) :
    let X := matMul L V b d b
    let D := disc H X b b
    Γ ⊢[PRAAx] matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏
      le one I ⋏ nonzero D ⋏ le (pw I two*magnitude D) (pw M two*pw Δ l*denominatorOf D) := by
  intro X D
  have bound := transfer_cleared eq raw
  ipra_rw [size] at bound using [subst_magnitude,subst_denominatorOf,subst_disc,subst_matMul]
  have result := index_limit hm hd hz bound
  have nz := isometry_nonzero result.andE₂.andE₁ (matEq_refl (metricGram H X b b) b b)
  exact .andI (ratInv_mul_left X b nz) result

#print axioms transfer_cleared
#print axioms gram_limit

end LeanProofs.IPRA.Analysis.RationalJacobi
