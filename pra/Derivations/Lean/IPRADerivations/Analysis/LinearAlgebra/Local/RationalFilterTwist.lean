import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterRegular

/-! # The same filter kills the nonconstant powers of every twist -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (matMul_zero_right subst_zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep isCommRatAlg subst_isCommRatAlg)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e S d A B m n : PTm k}

theorem annihilates_twist (U : PTm k) (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (kill : Γ ⊢[PRAAx] annihilates E d A B S m n) :
    Γ ⊢[PRAAx] annihilates E d A B (twistedMatrix E S d U) m n := by
  unfold annihilates
  ipra_enter [hi,pos] with [comm,act,kill] using [subst_isCommRatAlg,subst_respects,
    subst_annihilates,subst_filtered,subst_matEq,subst_power,subst_twistedMatrix,subst_zeroMat]
  ipra_scope i _ _ shifting [E,e,d,S,U,A,B,m]
  let T := orbitProduct E' e' S' d' U' i
  exact ipra_chain matEq_trans [
    filtered_congr E' A' B' m' (twisted_power U' i comm act),
    filtered_regular A' B' (power S' d' i) m' T comm,
    matMul_congr_right (regRep E' d' T) d' d' d' (annihilates_at kill hi pos),
    matMul_zero_right _ _ _ _]

#print axioms annihilates_twist

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
