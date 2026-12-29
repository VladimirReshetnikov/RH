import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralFitting
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing

/-! # Clearing a stable projector from the traces of a representative

The polynomial selected by the representative has integral coefficients
after scaling. Evaluating it on the cleared action therefore clears the
stable projector of the original action at the same depth. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (sameTraces)
open RationalEntryExpansion (cleared)
open RationalMatrixAlgebra (integralRect integralRect_congr_matEq matEq_symm)
open RationalMatrixScaling (scaleMat wellFormedRect_scaleMat)
open RationalSignedInteger (natCode)
open RationalStableProjector (fitting)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a A b m U : PTm n}

theorem stable_cleared (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] le one b)
    (ia : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode b) A m m) m m)
    (tr : Γ ⊢[PRAAx] sameTraces U (scaleMat (natCode b) A m m) m)
    (high : Γ ⊢[PRAAx] le (stableDepth p m U) a) :
    Γ ⊢[PRAAx] cleared p a (fitting A m) m m :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaled_stable_polynomial p a hm hb tr))
    (scalarHorner_integral _ _ hp ia (stable_coefficients hp high))

#print axioms stable_cleared

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
