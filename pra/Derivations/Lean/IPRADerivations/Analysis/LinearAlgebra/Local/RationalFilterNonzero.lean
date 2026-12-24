import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity

/-! # A surviving scalar term witnesses a nonzero orbit sum -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalArgmin (rationalEq_congr)
open RationalBlockTriangular (zeroMat zeroMat_at)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (natCode_inj)
open RationalSignedInteger (natCode)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E d A B P m r n : PTm k}

theorem scalar_identity_nonzero (hd : Γ ⊢[PRAAx] le one d) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] neg (matEq (scaleMat (natCode r) (identityMat d) d d) (zeroMat d d) d d) := by
  unfold neg
  ipra_enter [h] with [hd,hr]
  have z : Γ ⊢[PRAAx] matEq (zeroMat d d) (scaleMat (natCode r) (zeroMat d d) d d) d d := by
    ipra_mat_expr
  have id := cancel_scale hr (matEq_trans h z.wk)
  have eq := rationalEq_congr (identityMat_diag d zero zero hd hd (.eqRefl _))
    (zeroMat_at d d zero zero hd hd) (matEq_at id hd hd)
  exact succ_ne_zero (natCode_inj (r := one) (m := zero) eq)

theorem filtered_orbit_nonzero (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le one r) (hn : Γ ⊢[PRAAx] le one n)
    (unit : Γ ⊢[PRAAx] matEq (filtered E d A B (identityMat d) m) (identityMat d) d d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B P m n) :
    Γ ⊢[PRAAx] neg (matEq (scaledOrbit P d r n) (zeroMat d d) d d) := by
  have read := filtered_orbit E d A B P m r n hn unit kill
  have nz := scalar_identity_nonzero hd (pw_one_le hr (pred n))
  refine .impI (nz.wk.impE ?_)
  exact ipra_chain matEq_trans [matEq_symm read.wk,
    filtered_congr E A B m Prf.hyp0,filtered_zero_input E d A B m]

#print axioms scalar_identity_nonzero
#print axioms filtered_orbit_nonzero

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
