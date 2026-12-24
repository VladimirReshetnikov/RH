import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPowerSum

/-! # Argument arrays for the two Jacobi character sums

The argument array starts at zero. The companion array starts at two,
so its first entry corresponds to the first nonexceptional column. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Combinatorics
open BinomialMoments (moment)
open TeichmullerWeights (powerSum powersOf_at)
open private argument_power from
  IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiProductLift

variable {n : ℕ} {Γ : List (Fm PTm n)}

def arguments : PTm 2 := argument (fstT (var 1)) (sndT (var 1)) (var 0)
def companions : PTm 2 := companion (fstT (var 1)) (sndT (var 1)) (succ (succ (var 0)))

theorem arguments_at (q j i : PTm n) :
    Γ ⊢[PRAAx] inst2 arguments i (pairT q j) ≐ argument q j i := by
  ipra_eval [arguments,subst_argument]

theorem companions_at (q j i : PTm n) :
    Γ ⊢[PRAAx] inst2 companions i (pairT q j) ≐ companion q j (succ (succ i)) := by
  ipra_eval [companions,subst_companion]

theorem arguments_power (q j N : PTm n) :
    Γ ⊢[PRAAx] powerSum arguments q (pairT q j) N ≐ moment q (j*N) N (pred q) := by
  unfold powerSum moment
  ipra_sum_congr [_hi] using [subst_pairT,BinomialMoments.subst_data]
  refine (powersOf_at arguments _ _ _).eqTrans ?_
  exact (congrAp2 powF (.eqRefl _) (arguments_at _ _ _)).eqTrans (argument_power _ _ _ _)

theorem companions_power (q j N : PTm n) :
    Γ ⊢[PRAAx] powerSum companions (monus q two) (pairT q j) N ≐ companionTotal q j N := by
  unfold powerSum companionTotal
  ipra_sum_congr [_hi] using [subst_pairT,subst_data,inst2_shiftBody]
  refine (powersOf_at companions _ _ _).eqTrans ?_
  exact (congrAp2 powF (.eqRefl _) (companions_at _ _ _)).eqTrans (companion_at _ _ _ _).eqSymm

#print axioms arguments_at
#print axioms companions_at
#print axioms arguments_power
#print axioms companions_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
