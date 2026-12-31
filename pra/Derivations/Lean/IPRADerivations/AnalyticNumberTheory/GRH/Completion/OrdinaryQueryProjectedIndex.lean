import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClassProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftSymmetry

/-! # Projected values depend only on the attained class

The identification of two class lookups propagates under every common
right multiplier. The resulting left translation preserves the relative
rank of a pair, hence also the entries of the regular kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 86000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (kernel_orbit)
open PrincipalSlots (first second width places groupSize liftBody unitRow markedWeight markedParameter)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)


variable {M : PRAModel} {z : M.V} {b x j r i l : PTm 1}
  (hi : dominatesAt M z x)
  (complete : Simultaneous M z (rankComparison codeRows codeIndex)
    (inst1 (rankCount cutoffCoordinate) x) b x)
  (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
  (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
  (hit : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
    inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z)

include hi complete hj hr g h hit

theorem dominatesAt.projected_lift_agree {k m : PTm 1} (hk : lt k m ∈ theory M z)
    (W : PTm 3) (a : PTm 1) :
    (cell (projectedLift W b x j b m a) i k ≐
      cell (projectedLift W b x r b m a) l k) ∈ theory M z := by
  ipra_derive [bd := hi.principal_parameters.1,g,h,hk,
    e := hi.lift_orbit_base complete hj hr g h hit]
  exact kernel_orbit markedWeight W (inst1 markedParameter x) a
    (q := inst1 first x) (p := inst1 second x) (d := inst1 width x) (f := inst1 places x)
    bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ g h hk e

theorem dominatesAt.projected_sum_agree (W : PTm 3) (k a : PTm 1) :
    (projectedSum W b x j b i k a ≐ projectedSum W b x r b l k a) ∈ theory M z := by
  have hk : lt k (k+one) ∈ theory M z := by
    ipra_derive []
    ipra_le!
  ipra_derive [p := hi.projected_lift_agree complete hj hr g h hit hk W a,
    u := hi.projected_lift_at hj g hk W b a,v := hi.projected_lift_at hr h hk W b a]
  exact u.eqSymm.eqTrans (p.eqTrans v)

#print axioms dominatesAt.projected_lift_agree
#print axioms dominatesAt.projected_sum_agree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
