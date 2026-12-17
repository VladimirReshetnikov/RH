import IPRADerivations.Analysis.LinearAlgebra.Local.RationalValuationClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerContraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-! # A nilpotent reduction gives a uniform denominator-clearing power -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_zero power_add power_product power_integral commutes)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B T m k p e : PTm n}

theorem nilpotent_product (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T m e) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (c : Γ ⊢[PRAAx] commutes T B m) (wf : Γ ⊢[PRAAx] wellFormedRect A m m)
    (eq : Γ ⊢[PRAAx] matEq A (matMul T B m m m) m m) :
    Γ ⊢[PRAAx] nilpotentAt p A m e := by
  have i := integralRect_matMul _ _ _ _ _ _ hp nil.andE₁ ib
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp wf eq i)
    (of_equal hp (power_product e eq c)
      (integral_right hp nil.andE₂ (power_integral _ _ _ _ hp ib)))

theorem power_bound (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T m e) :
    Γ ⊢[PRAAx] bound p (power T m (j*e)) m m (ZT.ofNat j) := by
  ipra_binduct j using [subst_bound,subst_power]
  · ipra_rw [zero_mul,power_zero] using [subst_bound,subst_power]
    exact of_integral hp (integralRect_identityMat _ _ hp)
  · ipra_step [ih] with [hp,nil] using [subst_prime,subst_nilpotentAt,subst_bound,subst_power]
    ipra_rw [succ_mul] using [subst_bound,subst_power]
    refine of_equal hp (power_add _ _ _ _) (change_bound ?_ (product hp ih nil.andE₂))
    exact congrAdd (succ_eq_add_one _) (zero_add zero)

theorem power_clears (A k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T m e) :
    Γ ⊢[PRAAx] integralRect p (matMul (power T m (clearMatExp p A m k * e)) A m m k) m k := by
  have c := power_bound (clearMatExp p A m k) hp nil
  refine integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
    (change_bound ?_ (product hp c (clear_bound A m k hp)))
  let d := clearMatExp p A m k
  change Γ ⊢[PRAAx] zero + (zero+d) ≐ (d+zero) + zero
  ipra_ring

#print axioms nilpotent_product
#print axioms power_bound
#print axioms power_clears

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
