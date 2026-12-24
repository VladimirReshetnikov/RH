import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoSidedGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalFractionIncrement

/-! # Adding two bounded endpoints to a gap estimate

Each endpoint lies between zero and C, so the gap increases by at most C. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTwoSidedGap

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE reflexive transitive)
open RationalArithmetic (add)
open RationalOrderLaws (add_increment start_increment rationalLE_add_nonneg)

theorem with_endpoints {n : ℕ} {Γ : List (Fm PTm n)} {a b P Q m C H Z : PTm n}
    (h : Γ ⊢[PRAAx] gap a b (fraction H one)) (hm : Γ ⊢[PRAAx] le one m)
    (hp : Γ ⊢[PRAAx] le P (C*m)) (hq : Γ ⊢[PRAAx] le Q (C*m))
    (hz : Γ ⊢[PRAAx] le (H+C) Z) :
    Γ ⊢[PRAAx] gap (add a (fraction P m)) (add b (fraction Q m)) (fraction Z one) := by
  have side {s t p : PTm n} (q : PTm n)
      (old : Γ ⊢[PRAAx] rationalLE s (add t (fraction H one))) (cap : Γ ⊢[PRAAx] le p (C*m)) :
      Γ ⊢[PRAAx] rationalLE (add s (fraction p m)) (add (add t (fraction q m)) (fraction Z one)) := by
    have bound := fraction_order p m C one hm (le_refl _) (le_congr (one_mul p).eqSymm (.eqRefl _) cap)
    exact transitive (add_increment (le_refl one) hz old (rationalLE_add_nonneg (reflexive _) bound))
      (rationalLE_add_nonneg (start_increment t q hm) (reflexive _))
  exact .andI (side Q h.andE₁ hp) (side P h.andE₂ hq)

#print axioms with_endpoints

end LeanProofs.IPRA.Analysis.RationalTwoSidedGap
