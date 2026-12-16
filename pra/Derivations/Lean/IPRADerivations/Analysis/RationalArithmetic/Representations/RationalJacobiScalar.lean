import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Scalar cancellation in Jacobi's determinant identity -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalJacobiScalar

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalAlgebra
open RationalDivision
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap (x y z : PTm n) :
    Γ ⊢[PRAAx] multiply x (multiply y z) ≐ multiply y (multiply x z) :=
  (multiply_associative x y z).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative x y) (.eqRefl z)).eqTrans (multiply_associative y x z))

private theorem square_product (s t : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply s t) (multiply s t) ≐ multiply (multiply s s) (multiply t t) :=
  (multiply_associative s t _).eqTrans
    ((multiply_congr (.eqRefl s) (swap t s t)).eqTrans (multiply_associative s s _).eqSymm)

theorem cancel_left {g x y : PTm n} (nz : Γ ⊢[PRAAx] nonzero g)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply g x) (multiply g y)) :
    Γ ⊢[PRAAx] rationalEq x y := by
  have remove (z : PTm n) : Γ ⊢[PRAAx] rationalEq (multiply (reciprocal g) (multiply g z)) z :=
    rationalEq_trans (rationalEq_of_eq ((multiply_associative _ g z).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_left g nz) (.eqRefl z)).eqTrans (multiply_one_left z))))
      (rationalEq_recode z)
  exact rationalEq_trans (rationalEq_symm (remove x)) (rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_refl _) eq) (remove y))

/-- For g = s t and g y = t² h, cancellation of g gives s² y = g h.
No separate nonvanishing hypotheses on the two factors are needed. -/
theorem cancel {g y s t h : PTm n} (nz : Γ ⊢[PRAAx] nonzero g)
    (first : Γ ⊢[PRAAx] rationalEq g (multiply s t))
    (second : Γ ⊢[PRAAx] rationalEq (multiply g y) (multiply (multiply t t) h)) :
    Γ ⊢[PRAAx] rationalEq (multiply (multiply s s) y) (multiply g h) := by
  have sq := (multiply_rationalEq_congr first first).eqTrans (square_product s t)
  apply cancel_left nz
  apply rationalEq_of_eq
  exact (swap g (multiply s s) y).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) second).eqTrans
      ((multiply_associative _ _ h).eqSymm.eqTrans
        ((multiply_congr sq.eqSymm (.eqRefl h)).eqTrans (multiply_associative g g h))))

#print axioms cancel

end LeanProofs.IPRA.Analysis.RationalJacobiScalar
