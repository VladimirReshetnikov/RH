import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteGap
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Differences of rational codes in a common interval -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalEq rationalLE transitive)
open RationalArithmetic (add)
open RationalDivision (subtract rationalEq_add_zero_left)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (rationalLE_add_nonneg rationalLE_of_rationalEq_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem interval_mono {a b e : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE scalarZero a ⋏ rationalLE a b)
    (g : Γ ⊢[PRAAx] rationalLE b e) :
    Γ ⊢[PRAAx] rationalLE scalarZero a ⋏ rationalLE a e :=
  .andI h.andE₁ (transitive h.andE₂ g)

theorem interval_difference {s a c e : PTm n}
    (hs : Γ ⊢[PRAAx] rationalLE scalarZero s ⋏ rationalLE s e)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a ⋏ rationalLE a e)
    (hc : Γ ⊢[PRAAx] rationalEq c (subtract s a)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs c) e := by
  have side {x y : PTm n} (hx : Γ ⊢[PRAAx] rationalLE x e)
      (hy : Γ ⊢[PRAAx] rationalLE scalarZero y) : Γ ⊢[PRAAx] rationalLE x (add y e) :=
    rationalLE_of_rationalEq_left (rationalEq_add_zero_left x) (rationalLE_add_nonneg hy hx)
  exact rationalLE_of_rationalEq_left (abs_congr hc).eqSymm
    (abs_sub_le (side hs.andE₂ ha.andE₁) (side ha.andE₂ hs.andE₁))

#print axioms interval_mono
#print axioms interval_difference

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
