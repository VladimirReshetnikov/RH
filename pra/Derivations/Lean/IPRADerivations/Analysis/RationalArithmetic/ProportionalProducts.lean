import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Ratios obtained by comparing proportional products

Retain the common factor on the left when only its product with
the desired ratio will be used. This avoids dividing by that factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDivision

open_ipra
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c d r : PTm n}

theorem divide_of_product (hb : Γ ⊢[PRAAx] nonzero b)
    (h : Γ ⊢[PRAAx] rationalEq a (multiply c b)) :
    Γ ⊢[PRAAx] rationalEq (divide a b) c := by
  have e := (divide_rationalEq_congr hb h (rationalEq_refl b)).eqTrans
    ((divide_multiply_right c b b).eqTrans
      ((multiply_congr (.eqRefl c) (divide_self b hb)).eqTrans (multiply_one_right c)))
  exact rationalEq_trans (rationalEq_of_eq e) (rationalEq_recode c)

theorem multiply_divide_right (a b c : PTm n) :
    Γ ⊢[PRAAx] multiply (divide a b) c ≐ divide (multiply a c) b :=
  (multiply_associative a _ c).eqTrans
    ((multiply_congr (.eqRefl a) (multiply_commutative _ c)).eqTrans
      (divide_multiply_right a c b).eqSymm)

theorem ratio_times_factor (hb : Γ ⊢[PRAAx] nonzero b) (hr : Γ ⊢[PRAAx] nonzero r)
    (h : Γ ⊢[PRAAx] rationalEq (multiply b d) (multiply r (multiply a c))) :
    Γ ⊢[PRAAx] rationalEq (multiply (divide a b) c) (divide d r) := by
  let v := multiply (divide a b) c
  have shift : Γ ⊢[PRAAx] multiply v r ≐ divide (multiply r (multiply a c)) b :=
    (multiply_congr (multiply_divide_right a b c) (.eqRefl r)).eqTrans
      ((multiply_divide_right _ b r).eqTrans (divide_congr (multiply_commutative _ r) (.eqRefl b)))
  have e := rationalEq_trans (rationalEq_symm h) (rationalEq_of_eq (multiply_commutative b d))
  have step := rationalEq_trans (rationalEq_of_eq shift) (divide_of_product hb e)
  exact rationalEq_symm (divide_of_product hr (rationalEq_symm step))

theorem ratio_of_proportional (hb : Γ ⊢[PRAAx] nonzero b) (hc : Γ ⊢[PRAAx] nonzero c)
    (hr : Γ ⊢[PRAAx] nonzero r)
    (h : Γ ⊢[PRAAx] rationalEq (multiply b d) (multiply r (multiply a c))) :
    Γ ⊢[PRAAx] rationalEq (divide a b) (divide (divide d r) c) :=
  rationalEq_symm (divide_of_product hc (rationalEq_symm (ratio_times_factor hb hr h)))

#print axioms divide_of_product
#print axioms multiply_divide_right
#print axioms ratio_times_factor
#print axioms ratio_of_proportional

end LeanProofs.IPRA.Analysis.RationalDivision
