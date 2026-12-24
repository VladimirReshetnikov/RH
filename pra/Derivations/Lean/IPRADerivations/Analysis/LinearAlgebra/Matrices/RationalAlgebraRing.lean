import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraQuotient

/-! # The commutative ring of columns modulo provable equality -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalAlgebraQuotient

open_ipra
open RationalBlockTriangular (matMul_zero_right)
open RationalCoupled (algMul_comm)
open RationalMatrixDistributivity (matMul_add_right)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
variable (c : Γ ⊢[PRAAx] isCommRatAlg E e d)

private theorem commute (x y : Element c) : x * y = y * x := by
  induction x using ind c
  induction y using ind c
  exact sound c (algMul_comm c _ _)

private theorem unit_right (x : Element c) : x * 1 = x := by
  induction x using ind c
  exact sound c (algCoords_regRep E e d _ c.andE₁)

private theorem zero_right (x : Element c) : x * 0 = 0 := by
  induction x using ind c with | h X =>
  exact sound c (matMul_zero_right d d one (regRep E d X))

private theorem distribute (x y z : Element c) : x * (y + z) = x*y + x*z := by
  induction x using ind c with | h X =>
  induction y using ind c
  induction z using ind c
  exact sound c (matMul_add_right (regRep E d X) _ _ d d one)

instance instCommRing : CommRing (Element c) where
  mul_comm := commute c
  mul_assoc x y z := by
    induction x using ind c
    induction y using ind c
    induction z using ind c
    exact sound c (algMul_assoc c.andE₁ _ _ _)
  mul_one := unit_right c
  one_mul x := (commute c _ _).trans (unit_right c x)
  mul_zero := zero_right c
  zero_mul x := (commute c _ _).trans (zero_right c x)
  left_distrib := distribute c
  right_distrib x y z := by rw [commute c _ z, distribute, commute c z x, commute c z y]
  npow := npowRec

#print axioms instCommRing

end LeanProofs.IPRA.Analysis.RationalAlgebraQuotient
