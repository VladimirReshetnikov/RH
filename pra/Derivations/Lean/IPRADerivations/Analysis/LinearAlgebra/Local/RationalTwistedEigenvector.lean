import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLiveEigenColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledOrbitShift

/-! # A nonzero orbit sum yields an integral solution of the twisted equation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open RationalEigenColumn (eigenColumn eigenColumn_spec subst_eigenColumn)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e S d U r n : PTm k}

def twistedWitness (E S d U r n : PTm k) :=
  eigenColumn (scaledOrbit (twistedMatrix E S d U) d r n) d d

ipra_subst twistedWitness [subst_eigenColumn,subst_scaledOrbit,subst_twistedMatrix]

theorem twisted_solution (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (act : Γ ⊢[PRAAx] respects E S d)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (period : Γ ⊢[PRAAx] matEq (power S d n) (identityMat d) d d)
    (prod : Γ ⊢[PRAAx] matEq (orbitProduct E e S d U n)
      (scaleMat (natCode (pw r n)) e d one) d one)
    (nz : Γ ⊢[PRAAx] neg (matEq (scaledOrbit (twistedMatrix E S d U) d r n)
      (zeroMat d d) d d)) :
    let γ := twistedWitness E S d U r n
    Γ ⊢[PRAAx] integerRect γ d one ⋏ neg (vecZero γ d) ⋏
      matEq (algMul E d U (matMul S γ d d one)) (scaleMat (natCode r) γ d one) d one := by
  have iw := scaledOrbit_integer r n (twisted_integer base is' iu)
  have eq := scaledOrbit_eigen (twisted_period comm act period prod)
  have v := eigenColumn_spec iw nz eq
  exact .andI v.andE₁ (.andI v.andE₂.andE₁ (twisted_action v.andE₂.andE₂))

#print axioms subst_twistedWitness

#print axioms twisted_solution

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
