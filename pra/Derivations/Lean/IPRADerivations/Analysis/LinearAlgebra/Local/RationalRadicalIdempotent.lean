import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep

/-! # Integrality of idempotents by descent along a radical generator -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockRank (regular_comm)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg isCommRatAlg subst_isCommRatAlg
  inRegAlg subst_inRegAlg inRegAlg_id inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a m T P Y U e : PTm n}

theorem descend_integrality (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m P) (idem : Γ ⊢[PRAAx] idempotent P m) :
    Γ ⊢[PRAAx] integralRect p (matMul (power T m j) P m m m) m m ⟶
      bound p P m m (ZT.ofNat zero) := by
  ipra_binduct j using [subst_integralRect,subst_matMul,subst_power,subst_bound]
  · ipra_rw [power_zero] using [subst_integralRect,subst_matMul]
    exact .impI (of_equal hp.wk (matEq_symm (matMul_id_left _ _ _)) (of_integral hp.wk .hyp0))
  · ipra_step [ih] with [hp,s,r,t,it,reg,idem] using [subst_prime,subst_isCommRatAlg,
      subst_radicalAt,subst_inRegAlg,subst_integralRect,subst_matMul,subst_power,
      subst_bound,subst_idempotent]
    ipra_rw [power_succ] using [subst_integralRect,subst_matMul]
    have u := regular_power (var 0) s.andE₁ t
    have iu := power_integral _ _ _ (var 0) hp it
    refine .impI (ih.wk.impE (radical_step hp.wk s.wk r.wk t.wk u.wk reg.wk idem.wk iu.wk ?_))
    exact integralRect_congr_matEq _ _ _ _ _ hp.wk (wellFormedRect_matMul _ _ _ _ _)
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) .hyp0

/-- Every regular idempotent has nonnegative entrywise valuation whenever T
generates a radical ideal and its reduction is nilpotent. -/
theorem idempotent_bound (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] isCommRatAlg E a m) (r : Γ ⊢[PRAAx] radicalAt p E a T m)
    (t : Γ ⊢[PRAAx] inRegAlg E a m T) (nil : Γ ⊢[PRAAx] nilpotentAt p T m e)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m P) (idem : Γ ⊢[PRAAx] idempotent P m) :
    Γ ⊢[PRAAx] bound p P m m (ZT.ofNat zero) :=
  (descend_integrality (clearMatExp p P m m * e) hp s r t nil.andE₁ reg idem).impE
    (power_clears P m hp nil)

#print axioms descend_integrality
#print axioms idempotent_bound

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
