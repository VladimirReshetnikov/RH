import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Core.InductTactics

/-! The natural embedding into Gaussian rationals commutes with bounded sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalNaturalSum

open_ipra
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_add subst_naturalPoint)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Lift a natural-valued summand without changing the index or data. -/
def lift (c : PTm 2) : PTm 2 := naturalPoint c

theorem lift_at (c : PTm 2) (i z : PTm n) :
    inst2 (lift c) i z = naturalPoint (inst2 c i z) := by
  simp only [lift,inst2,subst_naturalPoint]

theorem point_congr {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] naturalPoint x ≐ naturalPoint y := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [e]

theorem count (c : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] sum (lift c) N z ≐ naturalPoint (ap2 (sumF c) N z) := by
  ipra_induct N using [subst_sum,subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
      (natural_point_zero.eqSymm.eqTrans (point_congr (sum_zero c z).eqSymm))
  · ipra_step [ih] using [subst_sum,subst_naturalPoint]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    rw [lift_at]
    exact (qadd_congr ih (.eqRefl _)).eqTrans
      ((natural_point_add _ _).eqTrans (point_congr (sum_succ' c _ _).eqSymm))

#print axioms count

end LeanProofs.IPRA.Analysis.GaussianRationalNaturalSum
