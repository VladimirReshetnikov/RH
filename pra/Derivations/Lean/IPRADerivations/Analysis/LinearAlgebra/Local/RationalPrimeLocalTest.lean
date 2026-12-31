import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeSeparation

/-! # Testing one regular block at the primes containing a generator

When AB vanishes modulo p, each value of BX belongs to the
annihilator of A. It suffices to test X at the prime kernels
containing A. Applied to the value at the unit, separation recovers
the bound on the whole regular block BX. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralRepresentation (orderData residuePlace subst_residuePlace)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A B X u T : PTm n}

theorem vanishes_on_value (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (ib : Γ ⊢[PRAAx] integralRect p B h h) (iu : Γ ⊢[PRAAx] integralRect p u h one)
    (tx : Γ ⊢[PRAAx] vanishes p E h T X h) :
    Γ ⊢[PRAAx] vanishes p E h T (matMul B (matMul X u h h one) h h one) one := by
  let R := regRep E h T
  have c := regular_commute alg (inRegAlg_regRep E a h T alg.andE₁) rb
  exact of_equal hp (ipra_chain matEq_trans [
    matEq_symm (matMul_assoc R B (matMul X u h h one) h h h one),
    matMul_congr_left _ _ _ _ c, matMul_assoc _ _ _ _ _ _ _,
    matMul_congr_right B h h one (matEq_symm (matMul_assoc R X u h h h one))])
    (integral_left hp ib (integral_right hp tx iu))

theorem prime_local_test (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (rb : Γ ⊢[PRAAx] inRegAlg E a h B)
    (ia : Γ ⊢[PRAAx] integralRect p A h h) (ib : Γ ⊢[PRAAx] integralRect p B h h)
    (ab : Γ ⊢[PRAAx] bound p (matMul A B h h h) h h (ZT.ofNat one))
    (rx : Γ ⊢[PRAAx] inRegAlg E a h X) (ix : Γ ⊢[PRAAx] integralRect p X h h)
    (test : Γ ⊢[PRAAx] atPrimes p E h A X h) :
    Γ ⊢[PRAAx] bound p (matMul B X h h h) h h (ZT.ofNat one) := by
  have alg := ord.andE₁.andE₁
  have u := integral_of_integer hp ord.andE₂.andE₂.andE₁
  have v := integralRect_matMul _ _ _ _ _ _ hp ix u
  have iw := integralRect_matMul _ _ _ _ _ _ hp ib v
  have aw := of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (integral_right hp ab v)
  have t : Γ ⊢[PRAAx] atPrimes p E h A (matMul B (matMul X a h h one) h h one) one := by
    unfold atPrimes
    ipra_enter [w,sel] with [hp,alg,rb,ib,u,test] using [subst_prime,subst_isCommRatAlg,
      subst_inRegAlg,subst_integralRect,subst_residuePlace,subst_vanishes,subst_matMul,subst_atPrimes]
    exact vanishes_on_value hp alg rb ib u (atPrimes_apply test w sel)
  exact regular_bound hp ord.andE₂.andE₁ (inRegAlg_mul alg.andE₁ rb rx)
    (of_equal hp (matMul_assoc _ _ _ _ _ _ _) (prime_separation hp ord red ra ia iw aw t))

#print axioms vanishes_on_value
#print axioms prime_local_test

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
