import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalInverseTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIsometryInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportComposition

/-! # Inverting a principal change of representative

In a trace basis an integral regular isometry has integral inverse.
The inverse therefore preserves the congruence to the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_modAt principal_inverse)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L : PTm 2} {E a C U h p D K γ t u : PTm n}

theorem inverse_change (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (f : Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h D K γ t u) :
    let m := U*h
    let A := changeAt L p m D (ratInv γ m) u t
    let B := changeAt L p m D γ t u
    Γ ⊢[PRAAx] integralRect p A m m ⋏ matEq (matMul A B m m m) (identityMat m) m m := by
  have alg := b.andE₂.andE₁.andE₁
  have gl := isometric_at hp alg l
  have gr := isometric_at hp alg r
  have k := transport_isometry alg gl gr f.andE₁
  have e := transport_inverse _ _ γ (U*h) gl.andE₁.andE₂ gr.andE₁.andE₂ f.andE₁.andE₁.andE₂
  have ai := integral_isometry_inverse hp b k (change_integral f.andE₂.andE₁ hp)
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) e ai)
    (matEq_trans (matMul_congr_left _ _ _ _ e) (ratInv_mul_left _ _ k.andE₁.andE₂))

theorem sends_inv
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D t)
    (r : Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D u)
    (f : Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h D K γ t u) :
    Γ ⊢[PRAAx] sends L E a (basisTraceGram E C h) U h D K (ratInv γ (U*h)) u t := by
  refine .andI (isometry_inv b.andE₂.andE₁.andE₁ f.andE₁) (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_le,hp] with [b,l,r,f] using [subst_traceBasis,subst_isometricPoint,subst_sends,
      subst_basisTraceGram,subst_prime,subst_changeAt,subst_ratInv,subst_integralRect]
    exact (inverse_change hp b l r f).andE₁
  unfold principalChange
  ipra_enter [leK,hp] with [b,l,r,f] using [subst_traceBasis,subst_isometricPoint,subst_sends,
    subst_basisTraceGram,subst_prime,subst_changeAt,subst_ratInv,subst_modAt,subst_val,subst_identityMat]
  have z := inverse_change hp b l r f
  exact principal_inverse hp z.andE₁ z.andE₂ (principal_change_at f.andE₂.andE₂ hp leK)

#print axioms inverse_change
#print axioms sends_inv

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
