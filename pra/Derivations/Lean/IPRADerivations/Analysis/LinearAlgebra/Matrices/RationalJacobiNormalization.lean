import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJacobiPotential

/-! # Checking a Jacobi step before division

A common positive denominator certifies both normalized coordinates.
For the comparison of squared pivots the only multiplier needed is
the fourth power of its reciprocal. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open RationalDivision (positive positive_nonzero divide reciprocal)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {c s d : PTm n}

theorem normalized_rotation (hd : Γ ⊢[PRAAx] positive d)
    (circle : (value Γ c)^2 + (value Γ s)^2 = (value Γ d)^2) :
    Γ ⊢[PRAAx] rotation (divide c d) (divide s d) := by
  apply derive
  ipra_scalar_norm [spread,sq,divide]
  calc
    _ = ((value Γ c)^2 + (value Γ s)^2) * (value Γ (reciprocal d))^2 := by ring
    _ = (value Γ d * value Γ (reciprocal d))^2 := by rw [circle]; ring
    _ = 1 := by rw [value_inverse (positive_nonzero hd)]; ring

def margin (h p c s d : Scalar Γ) :=
  (d^2*p)^2 - (2*((c^2-s^2)*p-c*s*h))^2

theorem normalized_shrinks (h p : PTm n) (hd : Γ ⊢[PRAAx] positive d)
    (bound : NN (margin (value Γ h) (value Γ p) (value Γ c) (value Γ s) (value Γ d))) :
    Γ ⊢[PRAAx] shrinks h p (divide c d) (divide s d) := by
  apply deriveLE
  ipra_scalar_norm [pivot,twice,sq,divide]
  let i := value Γ (reciprocal d)
  let D := value Γ d
  have inv : D*i = 1 := value_inverse (positive_nonzero hd)
  convert bound.mul (square (i^2)) using 1
  unfold margin
  linear_combination -(value Γ p)^2 * (D*i+1) * ((D*i)^2+1) * inv

#print axioms normalized_rotation
#print axioms normalized_shrinks

end LeanProofs.IPRA.Analysis.RationalJacobi
