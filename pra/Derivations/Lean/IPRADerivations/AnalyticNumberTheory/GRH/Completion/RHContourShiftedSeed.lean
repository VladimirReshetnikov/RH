import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourThreeSides

/-! Start on a disk lying strictly to the right of the contour edge,
then take one chart step to the original base. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftedSeed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open AgreementChainModel (centreApart modelCap four_positive)
open ChartDictionaryAffine (centreCap)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalReciprocal (bounded_negative)
open RHContourChartStep (rows)
open RHContourSeed (seed start)
open RHContourSegment (scale)
open RHContourSweepDegree (enough pay)
open RHContourThreeSides (base)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)
open WideTransformPair (stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightCentre (J F : PTm n) := qadd (base J) (radiusPoint one (num 8*F))

def direction : PTm n := qnegative (radiusPoint one (num 4))

def seedClock (Ru Rt F M L B N k : PTm n) :=
  stepDemand (B+modelCap Ru Rt one F M L) N k

theorem back_to_base (J F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] qadd (rightCentre J F) (qmul (scale F) direction) ≐ base J := by
  have h₂ : Γ ⊢[PRAAx] le one (two*F) := by ipra_pos with [hF]
  have h₈ : Γ ⊢[PRAAx] le one (num 8*F) := by ipra_pos with [hF]
  ipra_gauss_eq with [h₂,h₈] using [rightCentre, direction, scale, radiusPoint, radiusNumerator]

/-- A seed to the right of the edge supplies the starting rows on the
original contour once its one extra chart step has been paid. -/
theorem start_from_right (P N K rb κ f r0 Ru Rt J F M L B k : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (rightClear : Γ ⊢[PRAAx] centreApart rb Ru Rt (rightCentre J F) one F)
    (baseClear : Γ ⊢[PRAAx] centreApart rb Ru Rt (base J) one F)
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (poly : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) (rightCentre J F) one (two*F) L one)
    (cap : Γ ⊢[PRAAx] centreCap P (rightCentre J F) one (two*F) B one)
    (degree : Γ ⊢[PRAAx] enough Ru Rt F M N (seedClock Ru Rt F M L B N k))
    (approx : Γ ⊢[PRAAx] seed P K rb κ f r0 Ru Rt (rightCentre J F) F (seedClock Ru Rt F M L B N k)) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (base J) (scale F) k := by
  let p := seedClock Ru Rt F M L B N k
  have h₂ : Γ ⊢[PRAAx] le one (two*F) := by ipra_pos with [hF]
  have hm := radius_bounded one (two*F) h₂
  have ht : Γ ⊢[PRAAx] bounded direction one (num 4) :=
    bounded_negative _ _ _ four_positive (radius_bounded one (num 4) four_positive)
  have prior := start P N K rb κ f r0 Ru Rt (rightCentre J F) F M p hF hN hP rightClear res degree approx
  exact RHContourChartStep.step P N K rb κ f r0 Ru Rt (rightCentre J F) (base J)
    (scale F) direction F M L B p k hF hN hP hm ht (back_to_base J F hF) rightClear baseClear res
    poly cap (le_refl p) (pay Ru Rt F M N p k degree (RHContourSweepDegree.demand_grows _ _ _)) prior

#print axioms back_to_base
#print axioms start_from_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShiftedSeed
