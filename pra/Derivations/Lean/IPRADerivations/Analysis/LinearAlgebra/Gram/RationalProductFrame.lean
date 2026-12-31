import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFactorStabilizer
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoPrimeSend

/-! # Comparing a product of two local representatives with a third

Compute the frame at the dimension used by the transport test.
The action comparison can be given on the values of the point
program before they have been replaced by the representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt fixesRows subst_fixesRows)
open RationalStarAlgebraTraceForm (inRegAlg blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C m w h Q A B V X Y Z : PTm n}

def productFrame (p Q m h A B V : PTm n) :=
  let d := m*h
  let T := frame V (matMul A B d d d) d
  integralRect p T d d ⋏ fixesRows p one (blockMetric Q m h) d T d

ipra_subst productFrame [subst_integralRect,subst_fixesRows,subst_blockMetric,subst_frame,subst_matMul]

theorem product_frame (hp : Γ ⊢[PRAAx] prime p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (iq : Γ ⊢[PRAAx] inRegAlg E a h Q)
    (la : Γ ⊢[PRAAx] localIsometry p E a C m h A) (lb : Γ ⊢[PRAAx] localIsometry p E a C m h B)
    (lv : Γ ⊢[PRAAx] localIsometry p E a C m h V) (dim : Γ ⊢[PRAAx] m ≐ w)
    (x : Γ ⊢[PRAAx] X ≐ A) (y : Γ ⊢[PRAAx] Y ≐ B) (z : Γ ⊢[PRAAx] Z ≐ V)
    (agree : Γ ⊢[PRAAx] modAt p one
      (matMul (blockMetric Q m h) (matMul X Y (m*h) (m*h) (m*h)) (m*h) (m*h) (m*h))
      (matMul (blockMetric Q m h) Z (m*h) (m*h) (m*h)) (m*h) (m*h)) :
    Γ ⊢[PRAAx] productFrame p Q w h A B V := by
  ipra_rw [x,y,z] at agree using [subst_modAt,subst_matMul]
  have f := factor_stabilizer hp b iq lv (local_isometry_mul hp b la lb) agree
  ipra_rw [← dim] using [subst_productFrame]
  exact .andI f.andE₁.andE₂ f.andE₂

#print axioms subst_productFrame
#print axioms product_frame

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
