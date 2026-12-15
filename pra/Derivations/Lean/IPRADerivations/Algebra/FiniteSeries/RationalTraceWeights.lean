import IPRADerivations.Algebra.FiniteSeries.RationalTraceScaling
import IPRADerivations.Algebra.FiniteSeries.RationalMatrixReduction

/-! # A list of prime-integral scalar weights from coordinate rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Analysis
open RationalPolynomialPrimeIntegral (coefficients)
open RationalDeterminantPrimeIntegral (subst_integral)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceWeightBody : PTm 2 :=
  rationalTrace (entry (sndT (var 1)) (var 0)) (fstT (var 1))

def traceWeights (W T t : PTm n) := sequence traceWeightBody T (pairT t W)
ipra_subst traceWeights [subst_sequence]

theorem trace_weight_at (W T t i : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] entry (traceWeights W T t) i ≐ rationalTrace (entry W i) t := by
  refine (sequence_decode traceWeightBody hi).eqTrans ?_
  ipra_congr (rationalTrace (entry (var 0) (var 1)) (var 2) : PTm 3)
    with [snd_pair t W,.eqRefl i,fst_pair t W] using [inst2,traceWeightBody,subst_rationalTrace,subst_entry]

theorem integral_trace_weights (p W T t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] le one t) (unit : Γ ⊢[PRAAx] neg (dvd p t))
    (hw : Γ ⊢[PRAAx] integralRows p W T (succ t)) :
    Γ ⊢[PRAAx] coefficients p (traceWeights W T t) T := by
  unfold coefficients
  ipra_enter [hi] with [hp,ht,unit] using [Fermat.subst_prime,dvd,subst_integral,subst_entry,subst_traceWeights]
  exact integral_congr _ (trace_weight_at _ _ _ _ hi)
    (rational_trace_integral _ _ _ hp ht unit (hw.allOpen.wk.impE hi))

#print axioms trace_weight_at
#print axioms integral_trace_weights

end LeanProofs.IPRA.Algebra.FiniteSeries
