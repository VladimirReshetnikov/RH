import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupportMeasurement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupportTemplate

/-! # A common selected basis for all classes

Place the selected rational matrix in a segment of the polynomial
list. Its addresses determine the supports in every class. The
measurement already used for the graph controls these columns
through an inverse frame weight. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores)
open Primes (prime)
open RationalConstantMatrix (segment)
open RationalGraphColumns (S)
open RationalMatrixAlgebra (matMul)
open SpreadColumnBasis (Measurement)
open TableAddress (addresses addressBody)
open TerminalThetaPolynomial (assemble)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {t : Measurement n}
variable {p a b g B R L X N y order P c k G m r M o : PTm n}

def basisPackets (P c k X r o : PTm n) := assemble P (addresses o X r) c k X r

ipra_subst basisPackets

theorem basis_supports (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] templates p a g M m P c N G X)
    (stored : Γ ⊢[PRAAx] stores M o (segment B X r (pred m)))
    (target : Γ ⊢[PRAAx] t.checks U p R L X order y)
    (inv : Γ ⊢[PRAAx] t.inverseBound p b X) :
    Γ ⊢[PRAAx] supportTests p a b g M m (basisPackets P c k X r o) c N G X
      (S (matMul R B L X r) L r) r r :=
  assembled_supports (f := addressBody) hk hr src
    (SpreadColumnBasis.Measurement.changed_support hp target inv (support_table hm stored))

theorem basis_auxiliary (X o : PTm n)
    (src : Γ ⊢[PRAAx] auxiliaryBand p a g M m P c N k G r) :
    Γ ⊢[PRAAx] auxiliaryBand p a g M m (basisPackets P c k X r o) c N k G r :=
  assembled_auxiliary (addresses o X r) X src

#print axioms basis_supports
#print axioms basis_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
