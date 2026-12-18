import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAverageAllowance

/-! # Products of rational counts with small relative errors

Given exact integer readings D x = a and E y = b, a pair of
relative losses 1/L costs at most 3/L on the product, for L ≥ 1.
All order estimates before the last cancellation are natural. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E a b U V L x y : PTm n}

theorem product_ratio (hl : Γ ⊢[PRAAx] le one L)
    (ha : Γ ⊢[PRAAx] le (L*a) (D*(U*(L+one))))
    (hb : Γ ⊢[PRAAx] le (L*b) (E*(V*(L+one)))) :
    Γ ⊢[PRAAx] le (L*(a*b)) ((D*E)*((U*V)*(L+num 3))) := by
  apply Common.mul_cancel_le hl
  ipra_le sl (Common.mul_le_mul ha hb) + 𝔞 (D*E*(U*V))*sl hl

theorem read_product (hx : Γ ⊢[PRAAx] multiply (natCode D) x ≐ natCode a)
    (hy : Γ ⊢[PRAAx] multiply (natCode E) y ≐ natCode b) :
    Γ ⊢[PRAAx] multiply (natCode (D*E)) (multiply x y) ≐ natCode (a*b) :=
  (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans
    ((multiply_shuffle _ _ _ _).eqTrans ((multiply_congr hx hy).eqTrans (natCode_multiply _ _)))

theorem read_bound (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] multiply (natCode D) x ≐ natCode a)
    (ha : Γ ⊢[PRAAx] le (L*a) (D*b)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) x) (natCode b) := by
  apply cancel_scale hd
  exact rationalLE_congr ((multiply_interchange _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) hx).eqTrans (natCode_multiply _ _))).eqSymm
    (natCode_multiply _ _).eqSymm (natCode_order _ _ ha)

theorem read_product_ratio (hl : Γ ⊢[PRAAx] le one L)
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (hx : Γ ⊢[PRAAx] multiply (natCode D) x ≐ natCode a)
    (hy : Γ ⊢[PRAAx] multiply (natCode E) y ≐ natCode b)
    (ha : Γ ⊢[PRAAx] le (L*a) (D*(U*(L+one))))
    (hb : Γ ⊢[PRAAx] le (L*b) (E*(V*(L+one)))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (multiply x y)) (natCode ((U*V)*(L+num 3))) :=
  read_bound (Common.one_le_mul _ _ hd he) (read_product hx hy) (product_ratio hl ha hb)

#print axioms product_ratio
#print axioms read_product
#print axioms read_bound
#print axioms read_product_ratio

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
