import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalTraceDeterminant

/-! # Recovering exact power traces from a finite signature

A modulus larger than every numerator magnitude of a trace difference
detects equality at all the tested powers. The maximum of those magnitudes
also works as a precision exponent, uniformly in the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lt_pw)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalArgmin (rationalEq)
open RationalCyclicAction (power subst_power power_integral sameTraces)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (subtract subst_subtract rationalEq_zero_of_zabs_eq_zero
  add_subtract_cancel add_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (rational_equal_of_scalar_recode)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k a b A B m i N : PTm n}

namespace RationalPrimeDivisibility

theorem rationalEq_of_scalarResidue (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (small : Γ ⊢[PRAAx] lt (zabs (numeratorOf (subtract a b))) (pw p k))
    (h : Γ ⊢[PRAAx] scalarResidue p k a ≐ scalarResidue p k b) :
    Γ ⊢[PRAAx] rationalEq a b := by
  have d := (agreement_of_scalar_residue_eq hp ha hb h).andE₂
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have z := rationalEq_zero_of_zabs_eq_zero (a := subtract a b)
    ((Division.div_mod_of_lt pos small).andE₂.eqSymm.eqTrans d)
  exact rational_equal_of_scalar_recode a b (ipra_chain [← add_subtract_cancel a b,
    add_rationalEq_congr z (rationalEq_refl b), RationalDivision.add_zero_left b])

#print axioms rationalEq_of_scalarResidue

end RationalPrimeDivisibility

namespace RationalMatrixValuation

def traceGap (m A B i : PTm n) :=
  zabs (numeratorOf (subtract (matTrace (power A m (succ i)) m)
    (matTrace (power B m (succ i)) m)))

ipra_subst traceGap [subst_zabs,subst_numeratorOf,subst_subtract,subst_matTrace,subst_power]

private def gapProgram : PTm 2 :=
  traceGap (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def traceSeparation (m N A B : PTm n) := mx gapProgram N (pairT m (pairT A B))

ipra_subst traceSeparation [subst_mx,subst_pairT]

theorem traceGap_le (m A B : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (traceGap m A B i) (traceSeparation m N A B) := by
  refine le_congr ?_ (.eqRefl _) (le_mx gapProgram (x := pairT m (pairT A B)) hi)
  ipra_eval! [gapProgram,subst_traceGap]

theorem powerTrace_eq_of_traceSignature (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hk : Γ ⊢[PRAAx] le (traceSeparation m N A B) k)
    (h : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (matTrace (power A m (succ i)) m) (matTrace (power B m (succ i)) m) := by
  have small := lt_of_le_of_lt (le_trans (traceGap_le m A B hi) hk) (lt_pw hp.andE₁ k)
  exact RationalPrimeDivisibility.rationalEq_of_scalarResidue hp
    (trace_integral hp (power_integral p A m (succ i) hp ha))
    (trace_integral hp (power_integral p B m (succ i) hp hb)) small (traceDigit_eq hp hi h)

theorem sameTraces_of_traceSignature (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hk : Γ ⊢[PRAAx] le (traceSeparation m m A B) k)
    (h : Γ ⊢[PRAAx] traceSignature p k m m A ≐ traceSignature p k m m B) :
    Γ ⊢[PRAAx] sameTraces A B m := by
  unfold sameTraces
  ipra_enter [hi] with [hp,ha,hb,hk,h] using [subst_prime,subst_integralRect,subst_le,
    subst_traceSeparation,subst_traceSignature]
  exact powerTrace_eq_of_traceSignature hp ha hb hk h hi

#print axioms traceGap_le
#print axioms powerTrace_eq_of_traceSignature
#print axioms sameTraces_of_traceSignature

end RationalMatrixValuation
end LeanProofs.IPRA.Analysis
