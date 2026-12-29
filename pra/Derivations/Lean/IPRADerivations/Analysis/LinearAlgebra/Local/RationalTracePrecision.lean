import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature

/-! # Lowering the precision of a power trace signature

Each trace is integral. Agreement at the larger prime power therefore
gives the same digit at the smaller modulus, for every power tested. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power_integral)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalPrimeDivisibility (agreement_of_scalar_residue_eq scalar_residue_eq_of_agreement
  sDivisible_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k s A B m N : PTm n}

theorem traceSignature_lower (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (h : Γ ⊢[PRAAx] le k s)
    (eq : Γ ⊢[PRAAx] traceSignature p s m N A ≐ traceSignature p s m N B) :
    Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B := by
  refine traceSignature_ext ?_
  ipra_enter [hi] with [hp,ia,ib,h,eq] using [subst_prime,subst_integralRect,subst_traceSignature]
  have ta := trace_integral hp (power_integral _ _ _ (succ (var 0)) hp ia)
  have tb := trace_integral hp (power_integral _ _ _ (succ (var 0)) hp ib)
  exact scalar_residue_eq_of_agreement hp ta tb (sDivisible_mono hp h
    (agreement_of_scalar_residue_eq hp ta tb (traceDigit_eq hp hi eq)))

#print axioms traceSignature_lower

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
