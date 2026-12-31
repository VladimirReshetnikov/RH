import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointTwoPrimes

/-! # Integral isometric points of finite support

The prime-dependent integral condition holds through the cutoff.
It extends automatically to the other primes, and it is preserved by
adjoining identity blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralPoint (L : PTm 2) (E a C U h D t : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  Fm.all (le (var 0) (s D) ⟶ prime (var 0) ⟶
    localIsometry (var 0) (s E) (s a) (s C) (s U) (s h) (inst2 L (var 0) (s t)))

ipra_subst integralPoint [subst_prime,subst_localIsometry,subst_inst2]

variable {L : PTm 2} {E a C U h D t p q A B : PTm n}

theorem integral_point_isometric (g : Γ ⊢[PRAAx] integralPoint L E a C U h D t) :
    Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t := by
  unfold isometricPoint
  ipra_enter [_le,_hp] using [subst_basisTraceGram]
  exact (step_of_all g).andE₁

theorem integral_point_at (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (g : Γ ⊢[PRAAx] integralPoint L E a C U h D t) :
    Γ ⊢[PRAAx] localIsometry p E a C U h (point L p D (U*h) t) := by
  ipra_rcases lt_or_le D p as large | small with [hp,b,g]
  · ipra_rw [point_gt _ _ _ _ _ large] using [subst_localIsometry]
    exact local_isometry_identity U hp b
  ipra_rw [point_le _ _ _ _ _ small] using [subst_localIsometry]
  ipra_elim g at p with [small,hp] using [integralPoint,subst_prime,subst_localIsometry,subst_inst2]

theorem integral_point_border (V : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (g : Γ ⊢[PRAAx] integralPoint L E a C U h D t) :
    Γ ⊢[PRAAx] integralPoint (borderRows L) E a C (U+V) h D (borderArgs (U*h) (V*h) t) := by
  unfold integralPoint
  ipra_enter [low,hp] with [b,g] using [subst_prime,subst_traceBasis,subst_localIsometry,
    subst_inst2,subst_integralPoint,subst_borderArgs]
  ipra_rw [border_at] using [subst_localIsometry]
  apply local_isometry_border _ hp b
  ipra_elim g at (var 0) with [low,hp] using [integralPoint,subst_prime,subst_localIsometry,subst_inst2]

theorem two_prime_integral_point (b : Γ ⊢[PRAAx] traceBasis E a C h) (pq : Γ ⊢[PRAAx] lt p q)
    (f : Γ ⊢[PRAAx] localIsometry p E a C U h A) (g : Γ ⊢[PRAAx] localIsometry q E a C U h B) :
    Γ ⊢[PRAAx] integralPoint twoPrimeRows E a C U h q (twoPrimeArgs (U*h) p q A B) := by
  unfold integralPoint
  ipra_enter [low,hr] with [b,pq,f,g] using [subst_prime,subst_traceBasis,subst_localIsometry,
    subst_inst2,subst_twoPrimeArgs]
  ipra_scope r _ _ shifting [p,q,U,h,A,B]
  ipra_rw [← point_le twoPrimeRows r q' (U'*h') (twoPrimeArgs (U'*h') p' q' A' B') low]
    using [subst_localIsometry]
  ipra_rcases eq_or_ne r p' as ep | np with [b,pq,f,g,hr]
  · ipra_rw [ep,two_prime_left _ _ _ pq] using [subst_localIsometry,subst_point]
    exact f
  ipra_rcases eq_or_ne r q' as eq | nq with [b,pq,g,hr,np]
  · ipra_rw [eq,two_prime_right _ _ _ pq] using [subst_localIsometry,subst_point]
    exact g
  ipra_rw [two_prime_other _ _ _ np nq] using [subst_localIsometry]
  exact local_isometry_identity _ hr b

#print axioms integral_point_isometric
#print axioms integral_point_at
#print axioms integral_point_border
#print axioms two_prime_integral_point

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
