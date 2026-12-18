import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalCartesian

/-! For every Gaussian rational z, the norm of z² + 1 bounds the
distance from z to the conjugate of −z. The discarded square is the
square of the deviation of the squared norm of z from one. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.GaussianRationalCartesian

open_ipra
open ComplexLogarithmRemainder (add mul scale oneCode normSq normSq_eval)
open GaussianRationalConjugation (point point_represents)
open GaussianRationalHorner (qadd qmul qadd_represents qmul_represents positive_product)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (qnegative qnegative_represents qsub_represents bounded distanceBounded
  bounded_to_cleared bounded_of_cleared)
open GaussianRationalReciprocal (qone qone_represents_scaled re_conjugate im_conjugate)
open GaussianRootAlgebra (sub re_add im_add re_mul im_mul re_scale im_scale re_sub im_sub
  re_one im_one re_neg im_neg)
open RationalValueBounds (positive_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residual_identity (a E : PTm n) : Γ ⊢[PRAAx]
    normSq (add (mul a a) (scale (E*E) oneCode)) ≐
      E*E*normSq (sub (GaussianRationalReciprocal.conjugate (ComplexLogarithmRemainder.neg a)) a) +
      normSq (sub (scale (normSq a) oneCode) (scale (E*E) oneCode)) := by
  apply deriveNat
  ipra_simps
  simp only [normSq_eval,re_add,im_add,re_mul,im_mul,re_sub,im_sub,re_conjugate,im_conjugate,
    re_neg,im_neg,re_scale,im_scale,re_one,im_one]
  ipra_simps
  ring

theorem residual_conjugation {z A B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (qadd (qmul z z) qone) A B) :
    Γ ⊢[PRAAx] distanceBounded (point (qnegative z)) z A B := by
  let a := rawGaussian z
  let E := rawDen z
  let x := GaussianRationalReciprocal.conjugate (ComplexLogarithmRemainder.neg a)
  have he := raw_den_positive (Γ := Γ) z
  have he2 := positive_product _ _ he he
  have v := raw_represents (Γ := Γ) z
  have g := qadd_represents _ _ _ _ _ he2 (qmul_represents _ _ _ _ _ _ he he v v)
    (qone_represents_scaled _)
  have residual := bounded_to_cleared _ _ _ _ _ he2 hB g h
  have rhs := qsub_represents _ _ _ _ _ he
    (point_represents _ _ _ he (qnegative_represents _ _ _ v)) v
  apply bounded_of_cleared _ _ _ _ _ he hB rhs
  have lower : Γ ⊢[PRAAx] le (E*E*normSq (sub x a)) (normSq (add (mul a a) (scale (E*E) oneCode))) :=
    le_congr (.eqRefl _) (residual_identity a E).eqSymm (le_add_right _ _)
  exact positive_cancel he2 (le_congr (by ipra_ring) (by ipra_ring)
    (le_trans (mul_le_mul_left _ lower) residual))

#print axioms residual_identity
#print axioms residual_conjugation

end LeanProofs.IPRA.Analysis.GaussianRationalCartesian
