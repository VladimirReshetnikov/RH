import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledCorrelation

/-! # Relative loss when restricting a family to M of N entries

The restricted rank is M c. The moment still has an upper bound
of the form N c² Y. Clearing M² separates the rational calculations
from the loss (N/M)². -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative natCode_order)
open RationalArgmin (rationalEq rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (multiply_rationalEq_congr)
open RationalNaturalProducts (multiply_interchange multiply_shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N M s c X Y L A B : PTm n}

theorem squared_loss (ha : Γ ⊢[PRAAx] le one A)
    (keep : Γ ⊢[PRAAx] le (A*N) (M*(A+one))) :
    Γ ⊢[PRAAx] le ((N*N)*A) ((M*M)*(A+num 3)) := by
  have h := le_congr (.eqRefl _) (one_mul _).eqSymm keep
  exact le_congr (by ipra_ring) (by ipra_ring) (product_ratio ha h h)

theorem restricted_density (hm : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode M) c))
    (hx : Γ ⊢[PRAAx] rationalLE X (multiply (natCode N) (multiply (multiply c c) Y)))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode L) Y) (natCode (N*A)))
    (fit : Γ ⊢[PRAAx] le ((N*N)*A) ((M*M)*B)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) X) (natCode (B*s*s)) := by
  let a := natCode (M*M)
  let k := natCode N
  let t := natCode (s*s)
  let l := natCode L
  have e : Γ ⊢[PRAAx] multiply a (multiply c c) ≐ t :=
    (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans
      ((multiply_shuffle _ _ _ _).eqTrans
        ((multiply_rationalEq_congr hc hc).eqSymm.eqTrans (natCode_multiply _ _)))
  have middle : Γ ⊢[PRAAx] multiply a (multiply l (multiply k (multiply (multiply c c) Y))) ≐
      multiply k (multiply t (multiply l Y)) := by
    refine (multiply_interchange _ _ _).eqTrans ((multiply_congr (.eqRefl _)
      (multiply_interchange _ _ _)).eqTrans ((multiply_interchange _ _ _).eqTrans ?_))
    apply multiply_congr (.eqRefl _)
    exact (multiply_congr (.eqRefl _) ((multiply_associative _ _ _).eqSymm.eqTrans
      (multiply_congr e (.eqRefl _)))).eqTrans (multiply_interchange _ _ _)
  have upper := multiply_monotone _ _ _ (natCode_nonnegative N)
    (multiply_monotone _ _ _ (natCode_nonnegative (s*s)) h)
  have cap : Γ ⊢[PRAAx] le (N*(s*s*(N*A))) ((M*M)*(B*s*s)) := by
    ipra_le 𝔞 s*𝔞 s*sl fit
  apply cancel_scale (Common.one_le_mul _ _ hm hm)
  refine transitive (multiply_monotone _ _ _ (natCode_nonnegative (M*M))
    (multiply_monotone _ _ _ (natCode_nonnegative L) hx)) ?_
  refine transitive (rationalLE_congr middle.eqSymm ?_ upper)
    (rationalLE_congr (.eqRefl _) (natCode_multiply _ _).eqSymm (natCode_order _ _ cap))
  exact (multiply_congr (.eqRefl _) (natCode_multiply _ _)).eqTrans (natCode_multiply _ _)

theorem restricted_margin (hm : Γ ⊢[PRAAx] le one M)
    (hc : Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode M) c))
    (hx : Γ ⊢[PRAAx] rationalLE X (multiply (natCode N) (multiply (multiply c c) Y)))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode L) Y) (natCode (N*(L+num 3))))
    (keep : Γ ⊢[PRAAx] le ((L+num 3)*N) (M*((L+num 3)+one))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) X) (natCode ((L+num 9)*s*s)) :=
  restricted_density hm hc hx h
    (le_trans (squared_loss (by ipra_le!) keep) (mul_le_mul_left _ (by ipra_le!)))

#print axioms squared_loss
#print axioms restricted_density
#print axioms restricted_margin

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
