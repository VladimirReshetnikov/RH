import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOverorder
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.PrimeNumerals

/-! # Six local tests for the moving basis change

Away from the primes 2, 3, 5, 7, 11 and the twist prime d, the
residue algebra is reduced. Thus agreement at those six primes is
equivalent to a pair of inverse integral changes of basis. -/

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 3300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeDivisorSupport (of_dvd support_pow)
open PrimeNumerals (p2 p3 p5 p7 p11)
open Primes (prime)
open RationalIntegralRepresentation (OrderProgram subst_integralOutside strip_supported strip_exceptional)

variable {Γ : List (Fm PTm 1)} {d : PTm 1}

def exceptionalTests (d X : PTm 1) :=
  let O := movingOrder d X
  O.sameAt two ⋏ O.sameAt (num 3) ⋏ O.sameAt (num 5) ⋏ O.sameAt (num 7) ⋏
    O.sameAt (num 11) ⋏ O.sameAt d

theorem moving_integral_of_exceptional (X : PTm 1) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (tests : Γ ⊢[PRAAx] exceptionalTests d X) :
    Γ ⊢[PRAAx] (movingOrder d X).sameIntegral := by
  have h := moving_same_outside X hd res
  have fac : Γ ⊢[PRAAx] num 18480*d ≐
      pw two (num 4)*(num 3*(num 5*(num 7*(num 11*(d*one))))) := by
    ipra_rw [pw_numeral 2 4]
    ipra_ring
  have i := h.andE₁
  ipra_rw [fac] at i using [subst_integralOutside]
  unfold exceptionalTests at tests
  dsimp only at tests
  ipra_rcases tests as ⟨u,v,w,x,y,z⟩
  have i := strip_supported i (support_pow _ (of_dvd (dvd_refl two))) p2 u.andE₁
  have i := strip_exceptional i p3 v.andE₁
  have i := strip_exceptional i p5 w.andE₁
  have i := strip_exceptional i p7 x.andE₁
  have i := strip_exceptional i p11 y.andE₁
  exact OrderProgram.sameIntegral_of_outside h (strip_exceptional i hd z.andE₁)

theorem moving_integral_iff (X : PTm 1) (hd : Γ ⊢[PRAAx] prime d)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    Γ ⊢[PRAAx] Fm.iff (movingOrder d X).sameIntegral (exceptionalTests d X) := by
  refine .iffI ?_ (.impI (moving_integral_of_exceptional X hd.wk res.wk .hyp0))
  ipra_enter [h] with [hd]
  have atPrime {p} (hp : _ ⊢[PRAAx] prime p) := OrderProgram.sameAt_of_integral h hp
  exact ipra_and [atPrime p2,atPrime p3,atPrime p5,atPrime p7,atPrime p11,atPrime hd]

theorem exceptional_overorder_closed (d X : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (prime d ⟶ rem d (num 18480) ≐ num 9239 ⟶
        Fm.iff (movingOrder d X).sameIntegral (exceptionalTests d X)) := by
  refine closeUniv 1 ?_
  ipra_enter [hd,res]
  exact moving_integral_iff X hd res

#print axioms moving_integral_of_exceptional
#print axioms moving_integral_iff
#print axioms exceptional_overorder_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
