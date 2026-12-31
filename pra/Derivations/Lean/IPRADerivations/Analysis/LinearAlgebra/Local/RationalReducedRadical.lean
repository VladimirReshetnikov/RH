import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReducedOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep

/-! # The scalar radical generator for a reduced residue algebra

If pY and pY² are integral, then (pY)² is zero modulo p.
Reducedness makes pY zero modulo p as well, so Y is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power_succ power_zero)
open RationalIntegralBlocks (wellFormedRect_regRep)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (pPow subst_pPow integralRect_pPow_identity)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg
  inRegAlg_id inRegAlg_mul inRegAlg_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a m X : PTm n}

def scalarGenerator (p m : PTm n) := scaleMat (pPow p one) (identityMat m) m m

ipra_subst scalarGenerator [subst_scaleMat,subst_pPow,subst_identityMat]

theorem reduced_regular (hp : Γ ⊢[PRAAx] prime p) (red : Γ ⊢[PRAAx] reducedAt p E m)
    (rx : Γ ⊢[PRAAx] inRegAlg E a m X) (ix : Γ ⊢[PRAAx] integralRect p X m m)
    (sq : Γ ⊢[PRAAx] bound p (matMul X X m m m) m m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p X m m (ZT.ofNat one) := by
  have i := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_regRep _ _ _) (matEq_symm rx) ix
  exact of_equal hp rx (reduced_apply red i (of_equal hp (matEq_symm (matEq_matMul rx rx)) sq))

theorem reduced_radical (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (red : Γ ⊢[PRAAx] reducedAt p E m) :
    Γ ⊢[PRAAx] radicalAt p E a (scalarGenerator p m) m ⋏
      inRegAlg E a m (scalarGenerator p m) ⋏ nilpotentAt p (scalarGenerator p m) m one := by
  have t : Γ ⊢[PRAAx] inRegAlg E a m (scalarGenerator p m) :=
    inRegAlg_scale (pPow p one) (inRegAlg_id _ _ _ s.andE₁)
  refine .andI ?_ (.andI t (.andI (integralRect_pPow_identity p m one hp) ?_))
  · have st : Γ ⊢[PRAAx] primeMultiple p (identityMat m) (scalarGenerator p m) m :=
      matMul_id_left _ _ _
    unfold radicalAt
    ipra_enter [ry,i,ii] with [hp,s,red,t,st] using [subst_prime,subst_isCommRatAlg,
      subst_reducedAt,subst_inRegAlg,subst_primeMultiple,subst_identityMat,subst_scalarGenerator,
      subst_integralRect,subst_matMul,subst_bound]
    have rx := inRegAlg_mul s.andE₁ t ry
    refine prime_cancel hp st (of_equal hp (matMul_id_left _ _ _) (reduced_regular hp red rx i ?_))
    refine of_equal hp ?_ (prime_bound hp st ii)
    ipra_mat_mul [regular_comm s rx t]
  · ipra_rw [power_succ,power_zero] using [subst_bound,subst_matMul]
    exact of_equal hp (matMul_id_right _ _ _) (scaled_bound one hp (integralRect_identityMat p m hp))

#print axioms subst_scalarGenerator
#print axioms reduced_regular
#print axioms reduced_radical

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
