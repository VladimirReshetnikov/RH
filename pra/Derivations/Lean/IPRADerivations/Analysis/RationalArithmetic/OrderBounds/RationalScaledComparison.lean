import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedTriangle
import IPRADerivations.Core.Chain

/-! # Comparing two scaled observations at a common intermediate value -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (add_congr multiply_congr multiply_add multiply_negative
  multiply_associative multiply_commutative)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr)
open RationalSignedInteger (natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (a x y : PTm n) :
    Γ ⊢[PRAAx] multiply a (subtract x y) ≐ subtract (multiply a x) (multiply a y) :=
  (multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _))

private theorem exchange (a b x : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b x) ≐ multiply b (multiply a x) :=
  ipra_chain [← multiply_associative a b x, multiply_congr (multiply_commutative a b) (.eqRefl x),
    multiply_associative b a x]

/-- The two errors are measured at different scales. Clear both
denominators before adding them, then discard the positive factor dc. -/
theorem transfer_error {d c β t Q S Y A B : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] le one c)
    (value : Γ ⊢[PRAAx] multiply (natCode (d*c)) β ≐ t)
    (a : Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) (subtract t (multiply (natCode d) S)))) A one)
    (b : Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) S) (multiply (natCode c) Y))) B one) :
    Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) β) Y)) (A+d*B) one := by
  let D := natCode (d*c)
  let q := natCode Q
  let m := natCode d
  have l : Γ ⊢[PRAAx] multiply q (subtract t (multiply m S)) ≐
      subtract (multiply D (multiply q β)) (multiply m (multiply q S)) :=
    (distribute _ _ _).eqTrans (subtract_congr
      ((multiply_congr (.eqRefl q) value.eqSymm).eqTrans (exchange q D β)) (exchange q m S))
  have r : Γ ⊢[PRAAx] multiply m (subtract (multiply q S) (multiply (natCode c) Y)) ≐
      subtract (multiply m (multiply q S)) (multiply D Y) :=
    (distribute _ _ _).eqTrans (subtract_congr (.eqRefl _)
      ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr (natCode_multiply d c) (.eqRefl Y))))
  apply drop_scale (Common.one_le_mul _ _ hd hc)
  refine bound_congr (embed_congr (distribute _ _ _).eqSymm) (.eqRefl _) (.eqRefl _) ?_
  exact embed_triangle (bound_congr (embed_congr l) (.eqRefl _) (.eqRefl _) a)
    (bound_congr (embed_congr r) (.eqRefl _) (.eqRefl _) (scale_bound d b))

#print axioms transfer_error

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
