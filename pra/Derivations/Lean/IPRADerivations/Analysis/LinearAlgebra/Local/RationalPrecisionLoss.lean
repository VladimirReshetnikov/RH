import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Precise loss of digits on cancelling a prime power

Dividing a matrix congruence by p^e loses e digits, without an
integrality assumption on either unscaled matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalModuleLength (pPow pInvPow_props scaleMat_pInvPow_pPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (scaleMat_sub)
open RationalPrimeValuationOrder (atLeast_congr_bound zle_refl)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k m r A B C D : PTm n}

theorem cancel_power_bound (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p (scaleMat (natCode (pw p e)) A m r) m r (ZT.ofNat (e+k))) :
    Γ ⊢[PRAAx] bound p A m r (ZT.ofNat k) := by
  have a := of_equal hp (RationalMatrixScaling.scaleMat_congr_matEq
    (RationalDivision.rationalEq_of_eq (pPow_code p e)) (matEq_refl _ _ _)) h
  have inv := (pInvPow_props p e hp).andE₂
  refine of_equal hp (matEq_symm (scaleMat_pInvPow_pPow p e A m r hp)) ?_
  refine change_bound ?_ (bound_scale hp (atLeast_congr_bound (ZT.eq_symm inv)
    (.impI (zle_refl _))) a)
  unfold ZT.eq
  ipra_ring

theorem cancelPowerAt (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p (e+k) (scaleMat (natCode (pw p e)) A m r)
      (scaleMat (natCode (pw p e)) B m r) m r) :
    Γ ⊢[PRAAx] modAt p k A B m r :=
  cancel_power_bound hp (of_equal hp (scaleMat_sub _ _ _ _ _) h)

theorem congrAt (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] modAt p k B C m r)
    (ab : Γ ⊢[PRAAx] matEq A B m r) (cd : Γ ⊢[PRAAx] matEq C D m r) :
    Γ ⊢[PRAAx] modAt p k A D m r :=
  transAt hp (eqAt hp ab) (transAt hp h (eqAt hp cd))

theorem lowerAt (le : Γ ⊢[PRAAx] le k e) (h : Γ ⊢[PRAAx] modAt p e A B m r) :
    Γ ⊢[PRAAx] modAt p k A B m r :=
  bound_mono (le_congr (add_zero _).eqSymm (add_zero _).eqSymm le) h

#print axioms cancel_power_bound
#print axioms cancelPowerAt
#print axioms congrAt
#print axioms lowerAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
