import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature

/-! # Replacing the quotient without changing a power signature

At a fixed precision the trace difference on the full space
is the trace difference on the quotient. Only the first N powers
on the quotient are needed to preserve those N traces. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power_integral)
open RationalDeterminantPrimeIntegral (integral_add integral_negative)
open RationalMatrixAlgebra
open RationalPrimeDivisibility (subtract_of_residue_eq sDivisible_of_atLeast scalar_residue_eq_of_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k T Q J W Z r m N : PTm n}

theorem replaceQuotient.signature (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T r r) (iq : Γ ⊢[PRAAx] integralRect p Q m r)
    (ij : Γ ⊢[PRAAx] integralRect p J r m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (sec : Γ ⊢[PRAAx] modAt p k (matMul Q J m r m) (identityMat m) m m)
    (act : Γ ⊢[PRAAx] modAt p k (matMul Q T m r r) (matMul W Q m m r) m r)
    (sig : Γ ⊢[PRAAx] traceSignature p k m N Z ≐ traceSignature p k m N W) :
    Γ ⊢[PRAAx] traceSignature p k r N (replaceQuotient T Q J Z r m) ≐
      traceSignature p k r N T := by
  have ib := replaceQuotient.integral hp it iq ij iz
  apply traceSignature_ext
  ipra_enter [hi] with [hp,it,iq,ij,iw,iz,ib,sec,act,sig] using [subst_prime,subst_integralRect,
    subst_modAt,subst_matMul,subst_identityMat,subst_traceSignature,subst_traceDigit,subst_replaceQuotient]
  ipra_scope j _ _
  have tr := subtract_of_residue_eq hp
    (trace_integral hp (power_integral _ _ _ (succ j) hp iz))
    (trace_integral hp (power_integral _ _ _ (succ j) hp iw)) (traceDigit_eq hp hi sig)
  have eq := replaceQuotient.traceAt (succ j) hp it iq ij iw iz sec act tr
  have a := trace_integral hp (power_integral _ _ _ (succ j) hp ib)
  have b := trace_integral hp (power_integral _ _ _ (succ j) hp it)
  exact scalar_residue_eq_of_agreement hp a b
    (sDivisible_of_atLeast (integral_add _ _ _ hp a (integral_negative _ _ hp b)) eq)

#print axioms replaceQuotient.signature

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
