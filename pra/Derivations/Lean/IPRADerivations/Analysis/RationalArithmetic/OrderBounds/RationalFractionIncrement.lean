import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant

/-! # Adding increments with a fixed denominator -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalOrderLaws

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalAlgebra (add_associative)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalDivision (rationalEq_refl)
open RationalSquareMajorant (fraction_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b t p q u D : PTm n}

theorem add_fractions_le (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le (p+q) u) :
    Γ ⊢[PRAAx] rationalLE (add (fraction p D) (fraction q D)) (fraction u D) := by
  refine rationalLE_congr (fraction_add p D q D hd hd).eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ (Common.one_le_mul _ _ hd hd) hd ?_)
  ipra_le 𝔞 D * 𝔞 D * sl h

theorem start_increment (a p : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rationalLE a (add a (fraction p D)) :=
  rationalLE_of_add_nonneg (fraction_order zero one _ _ (le_refl _) hd (by ipra_le!))
    (rationalEq_refl _)

theorem add_increment (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (p+q) u)
    (h : Γ ⊢[PRAAx] rationalLE a (add t (fraction p D)))
    (step : Γ ⊢[PRAAx] rationalLE b (add a (fraction q D))) :
    Γ ⊢[PRAAx] rationalLE b (add t (fraction u D)) :=
  transitive step (transitive
    (rationalLE_congr (.eqRefl _) (add_associative _ _ _) (rationalLE_add_nonneg h (reflexive _)))
    (rationalLE_add_nonneg (reflexive _) (add_fractions_le hd hu)))

#print axioms add_fractions_le
#print axioms start_increment
#print axioms add_increment

end LeanProofs.IPRA.Analysis.RationalOrderLaws
