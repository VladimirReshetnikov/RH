import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant

/-! # Spending half a rational error allowance at each step -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalAlgebra (add_associative)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalDivision (rationalEq_add_zero_right)
open RationalSquareMajorant (fraction_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem geometric_step {a b T K D : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rationalLE (add a (fraction (two*K) D)) T)
    (g : Γ ⊢[PRAAx] rationalLE b (add a (fraction K D))) :
    Γ ⊢[PRAAx] rationalLE (add b (fraction (two*K) (D*two))) T := by
  have hd' := Common.one_le_mul _ _ hd Common.one_le_two
  refine transitive (rationalLE_congr (.eqRefl _) (add_associative _ _ _)
    (rationalLE_add_nonneg g (reflexive _))) (transitive (rationalLE_add_nonneg (reflexive _) ?_) h)
  refine rationalLE_congr (fraction_add K D (two*K) (D*two) hd hd').eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ (Common.one_le_mul _ _ hd hd') hd ?_)
  apply le_of_eq_add (d := zero)
  ipra_ring

theorem drop_fraction {a T K D : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] rationalLE (add a (fraction K D)) T) :
    Γ ⊢[PRAAx] rationalLE a T := by
  have hn := fraction_order zero one K D (le_refl _) hd
    (le_congr (mul_zero D).eqSymm (.eqRefl _) (zero_le _))
  exact transitive (rationalLE_of_rationalEq_left (rationalEq_add_zero_right a)
    (rationalLE_add_nonneg (reflexive a) hn)) h

#print axioms geometric_step
#print axioms drop_fraction

end LeanProofs.IPRA.Analysis.RationalOrderLaws
