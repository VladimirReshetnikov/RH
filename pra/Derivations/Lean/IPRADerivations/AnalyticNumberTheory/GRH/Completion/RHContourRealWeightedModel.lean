import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCancelledRootSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference

/-! The regularized real model satisfies its weighted root identity
at the anchor itself. The explicit part has only the barrier pole. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedModel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qadd qmul qmul_canonical)
open GaussianRationalMetric (qsub qnegative qsub_canonical)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open PoleSumAlgebra (poleSum)
open RHContourCancelledRootSum (reduced_root_difference)
open RHContourRealModelReference (anchor continuedModel)
open TubeMarksNodes (factorsApart)
open WeightedContourTables (chartOne)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (f r0 z : PTm n) :=
  let s := qsub z r0
  qmul f (qmul s (qsub qone s))

def explicit (K rb f r0 Ru Rt z : PTm n) :=
  qsub (qmul (weight f r0 z) (qmul K (reciprocal (qsub z rb))))
    (qadd qone (qmul f (qmul (anchor f r0 Ru Rt) (qsub z r0))))

private theorem left_one (u : PTm n) (hu : Γ ⊢[PRAAx] canonical u) : Γ ⊢[PRAAx] qmul qone u ≐ u :=
  (qmul_commutative _ _).eqTrans (qmul_one_right _ hu)

private theorem cancel (a b u : PTm n) (ab : Γ ⊢[PRAAx] qmul a b ≐ qone) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] qmul a (qmul b u) ≐ u :=
  (show Γ ⊢[PRAAx] qmul a (qmul b u) ≐ qmul (qmul a b) u by ipra_gauss_eq).eqTrans
    ((qmul_congr ab (.eqRefl _)).eqTrans (left_one u hu))

private theorem scale_inverse (f s v : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone) :
    Γ ⊢[PRAAx] qmul (qmul f (qmul s (qsub qone s))) (qmul (reciprocal s) v) ≐
      qmul f (qmul (qsub qone s) v) := by
  refine (show Γ ⊢[PRAAx] _ ≐ qmul s (qmul (reciprocal s) (qmul f (qmul (qsub qone s) v))) by
    ipra_gauss_eq).eqTrans ?_
  exact cancel s (reciprocal s) _ hs (qmul_canonical _ _)

private theorem scale_parts (f s κ P T U : PTm n)
    (hs : Γ ⊢[PRAAx] qmul s (reciprocal s) ≐ qone) :
    let A := qmul f (qmul s (qsub qone s))
    Γ ⊢[PRAAx] qmul A (qadd (qadd P (qmul κ (reciprocal s))) (qmul (reciprocal s) (qadd T U))) ≐
      qadd (qmul A P) (qadd (qmul (qsub qone s) (qmul f κ))
        (qadd (qmul f (qmul (qsub qone s) T)) (qmul f (qmul (qsub qone s) U)))) := by
  intro A
  have κpart : Γ ⊢[PRAAx] qmul A (qmul κ (reciprocal s)) ≐ qmul (qsub qone s) (qmul f κ) :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((scale_inverse f s κ hs).eqTrans (by ipra_gauss_eq))
  have roots : Γ ⊢[PRAAx] qmul A (qmul (reciprocal s) (qadd T U)) ≐
      qadd (qmul f (qmul (qsub qone s) T)) (qmul f (qmul (qsub qone s) U)) :=
    (scale_inverse f s (qadd T U) hs).eqTrans (by ipra_gauss_eq)
  refine (show Γ ⊢[PRAAx] _ ≐ qadd (qmul A P)
      (qadd (qmul A (qmul κ (reciprocal s))) (qmul A (qmul (reciprocal s) (qadd T U)))) by
    ipra_gauss_eq).eqTrans ?_
  exact qadd_congr (.eqRefl _) (qadd_congr κpart roots)

private theorem balance (P κf s Su St Su1 St1 : PTm n)
    (κeq : Γ ⊢[PRAAx] κf ≐ qsub (qsub St1 Su1) qone) :
    Γ ⊢[PRAAx]
      qadd P (qadd (qmul (qsub qone s) κf) (qadd (qsub St St1) (qsub Su1 Su))) ≐
      qadd (qsub St Su) (qsub P (qadd qone (qmul κf s))) := by
  ipra_gauss_eq with [κeq]

/-- With roots clear at the point and the anchor, the weighted
cancellation holds even at the anchor. No reciprocal of s − 1
occurs in this identity. -/
theorem scaled (K rb f r0 Ru Rt z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (hs : Γ ⊢[PRAAx] qmul (qsub z r0) (reciprocal (qsub z r0)) ≐ qone)
    (farU : Γ ⊢[PRAAx] factorsApart Ru z e F)
    (farT : Γ ⊢[PRAAx] factorsApart Rt z e F)
    (farU₁ : Γ ⊢[PRAAx] factorsApart Ru (chartOne r0) e F)
    (farT₁ : Γ ⊢[PRAAx] factorsApart Rt (chartOne r0) e F) :
    Γ ⊢[PRAAx] qmul (weight f r0 z) (continuedModel K rb f r0 Ru Rt z) ≐
      qadd (qsub (rootSum Rt (length Rt) z) (rootSum Ru (length Ru) z)) (explicit K rb f r0 Ru Rt z) := by
  let s := qsub z r0
  let κ := anchor f r0 Ru Rt
  let St := rootSum Rt (length Rt) z
  let Su := rootSum Ru (length Ru) z
  let St1 := rootSum Rt (length Rt) (chartOne r0)
  let Su1 := rootSum Ru (length Ru) (chartOne r0)
  let T := poleSum Rt (reducedList (reciprocal f) r0 Rt) (length Rt) z
  let U := poleSum Ru (reducedList (qnegative (reciprocal f)) r0 Ru) (length Ru) z
  let P := qmul K (reciprocal (qsub z rb))
  have gap : Γ ⊢[PRAAx] qsub qone s ≐ qsub (chartOne r0) z := by
    ipra_gauss_eq using [s,chartOne]
  have rt := reduced_root_difference Rt (reciprocal f) r0 z e F he hF farT₁ farT
  have ru := reduced_root_difference Ru (qnegative (reciprocal f)) r0 z e F he hF farU₁ farU
  have tRead : Γ ⊢[PRAAx] qmul f (qmul (qsub qone s) T) ≐ qsub St St1 :=
    (qmul_congr (.eqRefl _) ((qmul_congr gap (.eqRefl T)).eqTrans rt)).eqTrans
      (cancel f (reciprocal f) (qsub St St1) hf (qsub_canonical _ _))
  have uSign : Γ ⊢[PRAAx] qmul (qnegative (reciprocal f)) (qsub Su Su1) ≐
      qmul (reciprocal f) (qsub Su1 Su) := by ipra_gauss_eq
  have uRead : Γ ⊢[PRAAx] qmul f (qmul (qsub qone s) U) ≐ qsub Su1 Su :=
    (qmul_congr (.eqRefl _) ((qmul_congr gap (.eqRefl U)).eqTrans (ru.eqTrans uSign))).eqTrans
      (cancel f (reciprocal f) (qsub Su1 Su) hf (qsub_canonical _ _))
  have κread : Γ ⊢[PRAAx] qmul f κ ≐ qsub (qsub St1 Su1) qone := by
    change Γ ⊢[PRAAx] qmul f (qmul (qsub (qsub St1 Su1) qone) (reciprocal f)) ≐ _
    exact (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      (cancel f (reciprocal f) _ hf (qsub_canonical _ _))
  refine (scale_parts f s κ P T U hs).eqTrans ((qadd_congr (.eqRefl _)
    (qadd_congr (.eqRefl _) (qadd_congr tRead uRead))).eqTrans ?_)
  refine (balance (qmul (weight f r0 z) P) (qmul f κ) s Su St Su1 St1 κread).eqTrans ?_
  have κterm : Γ ⊢[PRAAx] qmul (qmul f κ) s ≐ qmul f (qmul κ s) := by ipra_gauss_eq
  exact qadd_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qsub_congr (.eqRefl _)
    (qadd_congr (.eqRefl _) κterm))

#print axioms scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedModel
