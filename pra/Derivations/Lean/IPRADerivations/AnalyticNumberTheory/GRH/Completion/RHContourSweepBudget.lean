import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSweepDegree

/-! Explicit upper bounds for the backward precision schedule. The
window degree enters this bound only through its binary length.
Each requested step costs at most a factor of 2^9 after adding
the fixed costs of the model, degree and cap. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward backward_succ backward_zero
  backward_index_congr)
open AgreementChainModel (modelCap)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open ModelGermPole (unit_succ)
open PrimeRemainderTwoRadiusChain (clock clock_zero clock_succ)
open PrimeRemainderTwoRadiusOverlap (stepPrecision)
open PrimeRemainderTwoRadiusPropagation (inputPrecision splitDegree)
open RHContourRowCode (demand demand_at)
open RHContourSweep (before startBits)
open RHContourSweepExit (target bits)
open WideTransformPair (stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offset (M k : PTm n) := k + binaryLength M + num 4
ipra_subst offset

private theorem double (M k i : PTm n)
    (h : Γ ⊢[PRAAx] le (offset M (clock M k i)) (offset M k * unit i)) :
    Γ ⊢[PRAAx] le (offset M (clock M k (succ i))) (offset M k * unit (succ i)) := by
  have eq : Γ ⊢[PRAAx] offset M (clock M k (succ i)) ≐ two * offset M (clock M k i) := by
    refine Prf.eqTrans (congrAdd (congrAdd (clock_succ _ _ _) (.eqRefl _)) (.eqRefl _)) ?_
    unfold offset stepPrecision inputPrecision splitDegree
    ipra_ring
  exact le_congr eq.eqSymm (Prf.eqTrans (by ipra_ring) (congrMul (.eqRefl _) (unit_succ i).eqSymm)) (mul_le_mul_left two h)

theorem inner (M k i : PTm n) :
    Γ ⊢[PRAAx] le (offset M (clock M k i)) (offset M k * unit i) := by
  ipra_induct_upto i
  · exact le_congr (congrAdd (congrAdd (clock_zero _ _) (.eqRefl _)) (.eqRefl _)).eqSymm
      ((congrMul (.eqRefl _) (pw_zero two)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))).eqSymm (le_refl _)
  · ipra_step [ih,_hlt]
    exact double _ _ _ ih

def budget (M N r k : PTm n) :=
  k+binaryLength M+num 7+(binaryLength (succ N)+r)
ipra_subst budget

theorem step (M N r k : PTm n) :
    Γ ⊢[PRAAx] le (budget M N r (stepDemand M N k)) (budget M N r k * unit (num 9)) := by
  have h := inner (Γ := Γ) M (k+two) (num 8)
  have hp := mul_le_mul_left (binaryLength (succ N)+r+one) (unit_positive (Γ := Γ) (num 8))
  refine le_congr (.eqRefl _) (congrMul (.eqRefl _) (unit_succ (num 8))).eqSymm ?_
  ipra_le! with [h,hp] using [budget,stepDemand,inputPrecision,splitDegree,offset]

def cost (i : PTm n) := unit (num 9*i)
ipra_subst cost

theorem cost_add (i j : PTm n) :
    Γ ⊢[PRAAx] cost i * cost j ≐ cost (i+j) :=
  (pw_add two (num 9*i) (num 9*j)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))

private theorem advance (M N r T k i : PTm n)
    (h : Γ ⊢[PRAAx] le (budget M N r (backward demand T k i (pairT M N)))
      (budget M N r k * cost i)) :
    Γ ⊢[PRAAx] le (budget M N r (backward demand T k (succ i) (pairT M N)))
      (budget M N r k * cost (succ i)) := by
  have e := (backward_succ (Γ := Γ) demand T k i (pairT M N)).eqTrans (demand_at _ _ _ _)
  have extra : Γ ⊢[PRAAx] cost i * unit (num 9) ≐ cost (succ i) :=
    (pw_add two (num 9*i) (num 9)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  exact le_congr (congrAdd (congrAdd (congrAdd e (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqSymm
    ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) extra))
    (le_trans (step _ _ _ _) (mul_le_mul_right _ h))

theorem run (M N r T k i : PTm n) :
    Γ ⊢[PRAAx] le (budget M N r (backward demand T k i (pairT M N)))
      (budget M N r k * cost i) := by
  ipra_induct_upto i
  · have e : Γ ⊢[PRAAx] cost zero ≐ one :=
      (congrAp2 powF (mul_zero _) (.eqRefl _)).eqTrans (pw_zero _)
    exact le_congr (congrAdd (congrAdd (congrAdd (backward_zero _ _ _ _) (.eqRefl _))
      (.eqRefl _)) (.eqRefl _)).eqSymm ((congrMul (.eqRefl _) e).eqTrans ((mul_comm _ _).eqTrans (one_mul _))).eqSymm
      (le_refl _)
  · ipra_step [ih,_hlt]
    exact advance _ _ _ _ _ _ ih

theorem segment (Ru Rt F A L B N r T k : PTm n) :
    let M := B+modelCap Ru Rt one F A L
    Γ ⊢[PRAAx] le (budget M N r (before Ru Rt F A L B N T k)) (budget M N r k * cost T) := by
  intro M
  have e := backward_index_congr (Γ := Γ) demand T k (pairT M N) (monus_zero T)
  exact le_congr (congrAdd (congrAdd (congrAdd e (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqSymm
    (.eqRefl _) (run _ _ _ _ _ _)

theorem cost_one : Γ ⊢[PRAAx] cost (one : PTm n) ≐ unit (num 9) :=
  congrAp2 powF (by ipra_ring) (.eqRefl _)

private theorem join {x y z i j : PTm n}
    (h : Γ ⊢[PRAAx] le x (y * cost i)) (k : Γ ⊢[PRAAx] le y (z * cost j)) :
    Γ ⊢[PRAAx] le x (z * cost (j+i)) :=
  le_trans h (le_congr (.eqRefl _) ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (cost_add _ _)))
    (mul_le_mul_right _ k))

def turns (T : PTm n) := one+T+T+T

theorem total (Ru Rt F A L B N r T D : PTm n) :
    let M := B+modelCap Ru Rt one F A L
    let p := target Ru Rt F A L B N D
    Γ ⊢[PRAAx] le (budget M N r (startBits Ru Rt F A L B N T p))
      (budget M N r (bits D) * cost (turns T)) := by
  intro M p
  let next := before Ru Rt F A L B N T
  have exit : Γ ⊢[PRAAx] le (budget M N r p) (budget M N r (bits D) * cost one) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) cost_one.eqSymm) (step _ _ _ _)
  have seg := segment (Γ := Γ) Ru Rt F A L B N r T
  exact join (seg (next (next p))) (join (seg (next p)) (join (seg p) exit))

#print axioms inner
#print axioms step
#print axioms segment
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSweepBudget
