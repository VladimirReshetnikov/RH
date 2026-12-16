import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCross
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # Nonnegativity of the diagonal contribution with index zero omitted -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (hsNormSq_nonneg)
open RationalConvexSecants (nonnegative)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalArgmin (rationalLE_congr)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalArithmetic (multiply_monotone)
open RationalDivision (multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eligible_nonnegative (X : PTm 2) (K x : PTm n) {G H s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] nonnegative (eligibleMass X G H s K x) := by
  unfold eligibleMass
  apply sum_nonnegative
  unfold nonnegativeRows
  ipra_enter [_hi] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,subst_inst2,subst_pairT]
  exact rationalLE_congr (multiply_zero_right _) (eligibleRow_at _ _ _ _ _ _).eqSymm
    (multiply_monotone _ _ _ (natCode_nonnegative _) (hsNormSq_nonneg _ _ _ _ _ gs gp hs hp))

#print axioms eligible_nonnegative

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
