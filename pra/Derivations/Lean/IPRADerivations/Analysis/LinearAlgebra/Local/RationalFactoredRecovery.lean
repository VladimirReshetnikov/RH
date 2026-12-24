import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareRecovery
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceRecoveryScale

/-! # Constructing a decoder from a fixed left inverse -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open PlaceScale (recoveryCost recovery_fit)
open RationalBlockTriangular (matAdd)
open RationalEmbeddedLength (entries entries_mul)
open RationalMatrixAlgebra (matEq matMul identityMat matEq_trans matMul_congr_right)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {Q R c G H W P E C J Z : PTm 1}

/-- If WG approximates a fixed invertible pairing scaled by Q²,
the left inverse P of the pairing gives the decoder PW. -/
theorem SquareRecovery.of_factor
    (hd : le one p.d ∈ theory M x) (hc : le one C ∈ theory M x) (hj : le one J ∈ theory M x)
    (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x) (eq : (Q ≐ c*R) ∈ theory M x)
    (floor : le (recoveryCost p.d C J Z (factor p.d p.D)) c ∈ theory M x)
    (left : matEq (matMul P H p.d p.d p.d) (identityMat p.d) p.d p.d ∈ theory M x)
    (inv : entries P p.d p.d C ∈ theory M x)
    (dual : entries W p.d p.d (J*Q) ∈ theory M x)
    (err : entries E p.d p.d (Q*Z) ∈ theory M x)
    (approx : matEq (scaleMat (natCode (Q*Q)) H p.d p.d)
      (matAdd (matMul W G p.d p.d p.d) E p.d p.d) p.d p.d ∈ theory M x) :
    SquareRecovery M x p G R := by
  refine ⟨matMul P W p.d p.d p.d,matMul P E p.d p.d p.d,p.d*(C*(J*Q)),p.d*(C*(Q*Z)),Q*Q,
    ?_,ipra_fact [inv,dual] => entries_mul inv dual,ipra_fact [inv,err] => entries_mul inv err,
    ?_,ipra_fact [floor,hr,eq] => recovery_fit floor hr eq⟩
  · ipra_derive [left,approx]
    refine matEq_trans ?_ (matEq_trans (matMul_congr_right P p.d p.d p.d approx) ?_)
    · ipra_mat_expr [left]
    · ipra_mat_expr
  · ipra_derive [hd,hc,hj,hq]
    ipra_pos

#print axioms SquareRecovery.of_factor

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
