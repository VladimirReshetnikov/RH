import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientSignature

/-! # Characteristic annihilation from the traces of a split quotient

Replacing the quotient action leaves the power traces of the
ambient matrix unchanged to high precision. The characteristic
polynomial of the original matrix therefore kills the new action
on the quotient at the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt traceSignature replaceQuotient lowerAt)
open RationalCharacteristicVariation (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T Q J W Z r m : PTm n}

theorem monicAnnihilatorAt.of_quotient_signature (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral coefficients p r (pairT T r))
    (sec : Γ ⊢[PRAAx] modAt p (k+r*r) (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p (k+r*r) (matMul Q T m r r) (matMul W Q m m r) m r)
    (sig : Γ ⊢[PRAAx] traceSignature p (k+r*r) m r Z ≐ traceSignature p (k+r*r) m r W) :
    Γ ⊢[PRAAx] monicAnnihilatorAt coefficients p k Z m r (pairT T r) := by
  have ib := replaceQuotient.integral hp it iq ij iz
  have cut := replaceQuotient.action hp iq ij iw iz sec act
  have eq := replaceQuotient.signature hp it iq ij iw iz sec act sig
  have kill := monicAnnihilatorAt.of_traceSignature hp it ib eq.eqSymm
  exact monicAnnihilatorAt.quotient hp ib iz iq ij hf (lowerAt (le_add_right k (r*r)) sec)
    (lowerAt (le_add_right k (r*r)) cut) kill

#print axioms monicAnnihilatorAt.of_quotient_signature

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
