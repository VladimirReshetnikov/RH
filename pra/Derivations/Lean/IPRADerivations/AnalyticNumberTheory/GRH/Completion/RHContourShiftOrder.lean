import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepOrder

/-! Pay one extra step from a shifted seed disk on the right of
Re = 2. Bound the required digits linearly in the bit lengths of
the two model bounds, before the fixed cost of the contour path. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftOrder

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (modelCap modelRadius)
open GaussianRootSchedule (binaryLength)
open RHContourSweep (startBits)
open RHContourSweepBudget (budget cost turns total step cost_add cost_one)
open RHContourSweepDegree (enough)
open RHContourSweepExit (bits target)
open RHContourSweepOrder (height degree exponent log_degree covers)
open WideTransformPair (stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def order (Ru Rt F A L B T D : PTm n) :=
  RHContourSweepOrder.order Ru Rt F A L B (succ T) D

def digits (Ru Rt F A L B N T D : PTm n) :=
  stepDemand (B+modelCap Ru Rt one F A L) N
    (startBits Ru Rt F A L B N T (target Ru Rt F A L B N D))

theorem shifted_total (Ru Rt F A L B N r T D : PTm n) :
    let M := B+modelCap Ru Rt one F A L
    Γ ⊢[PRAAx] le (budget M N r (digits Ru Rt F A L B N T D))
      (budget M N r (bits D)*cost (turns (succ T))) := by
  intro M
  let p := target Ru Rt F A L B N D
  let s := startBits Ru Rt F A L B N T p
  have before := total (Γ := Γ) Ru Rt F A L B N r T D
  have after := le_congr (.eqRefl _) (congrMul (.eqRefl _) cost_one.eqSymm) (step (Γ := Γ) M N r s)
  have small := le_trans after (le_congr (.eqRefl _) ((mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl _) (cost_add _ _))) (mul_le_mul_right _ before))
  exact le_trans small (mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two
    (by ipra_le! using [turns])))

theorem pays (Ru Rt F A L B T D : PTm n) :
    let N := order Ru Rt F A L B T D + (one+one)
    let p := target Ru Rt F A L B N D
    Γ ⊢[PRAAx] enough Ru Rt F A N
      (stepDemand (B+modelCap Ru Rt one F A L) N (startBits Ru Rt F A L B N T p)) := by
  intro N p
  let r := binaryLength (modelRadius Ru Rt F A)
  let M := B+modelCap Ru Rt one F A L
  let s := digits Ru Rt F A L B N T D
  have cover := le_trans (shifted_total (Γ := Γ) Ru Rt F A L B N r T D) (covers M r (succ T) (bits D))
  have first : Γ ⊢[PRAAx] le (r+(s+two)) (budget M N r s) := by ipra_le! using [budget]
  exact le_trans first (le_trans cover (le_trans (le_add_right _ _) (le_succ_self _)))

theorem linear (M r T k : PTm n) :
    let e := height M r T k
    let N := degree M r T k+(one+one)
    Γ ⊢[PRAAx] le (budget M N r k) (num 3*e+num 5) := by
  intro e N
  have log := log_degree (Γ := Γ) (exponent e)
  unfold budget N degree
  ipra_le! with [log] using [e,exponent,height]

theorem precision (Ru Rt F A L B T D : PTm n) :
    let N := order Ru Rt F A L B T D + (one+one)
    let M := B+modelCap Ru Rt one F A L
    let r := binaryLength (modelRadius Ru Rt F A)
    let e := height M r (succ T) (bits D)
    Γ ⊢[PRAAx] le (digits Ru Rt F A L B N T D) ((num 3*e+num 5)*cost (turns (succ T))) := by
  intro N M r e
  have cover := shifted_total (Γ := Γ) Ru Rt F A L B N r T D
  exact le_trans (by ipra_le! using [budget])
    (le_trans cover (mul_le_mul_right _ (linear M r (succ T) (bits D))))

#print axioms shifted_total
#print axioms pays
#print axioms precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftOrder
