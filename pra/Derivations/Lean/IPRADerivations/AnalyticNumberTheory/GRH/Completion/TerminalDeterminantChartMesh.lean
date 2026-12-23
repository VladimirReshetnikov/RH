import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartFees
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMultiplierBudget

/-! # Paying for both chart transfers before selecting the columns

The initial mesh for the logarithm of the weight base is a lower bound
on the principal mesh, uniformly in the corrected determinant and rank.
It can therefore pay for both rational corrections ahead of selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleMultiple (baseExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Family LiftComparison SquareRatios multiplierBudget squareRow
  transferMesh transfer_meshes)
open TerminalCorrectedPrice (demandAt)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalJoinNearBound (baseLogDen)
open TerminalLocalHeight (Chart)
open TerminalRateHeckeBudget (ProductData gammaRow volumeRow)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

namespace TerminalRateClearing

theorem denominator_floor (s : Inputs) (x t B : PTm 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le B (denominator s x t B) := by
  let z := data s x t B zero
  let m := B*pw two (succ (baseExponent z.far))
  have low : Γ ⊢[PRAAx] le B (succ m) := le_trans
    (le_congr (Common.mul_one_right B) (.eqRefl _)
      (mul_le_mul_left B (pw_one_le Common.one_le_two _))) (le_succ_self m)
  have log : Γ ⊢[PRAAx] le B z.baseLogDen := le_trans low
    (le_congr (one_mul _) (fact_succ m zero).eqSymm
      (mul_le_mul_right (succ m) (factorial_positive m)))
  have full := (exact_scale s x t B sources.andE₁ sources.andE₂ large hB).andE₁
  unfold denominator at full
  have first := OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left full)
  have last := OrderTactics.one_le_of_mul_right full
  have cube : Γ ⊢[PRAAx] le B (pw z.baseLogDen (num 3)) :=
    le_trans log (le_base_pw (Common.one_le_succ two))
  exact le_congr ((Common.mul_one_right _).eqTrans (one_mul _)) (.eqRefl _)
    (Common.mul_le_mul (Common.mul_le_mul first cube) last)

#print axioms denominator_floor

end TerminalRateClearing

namespace TerminalDeterminantProduct

open TerminalRateClearing (denominator denominator_floor)

theorem principal_mesh_floor (s : Inputs) (t B I A h r : PTm 1) (R : ZB) (extra : PTm 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le B (principalPrice s t B I A h r R extra).mesh := by
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let N := count z+extra
  let D := denominator s x t B
  let F := copies (correction z A r R) (factor s t*baseLogDen s x t B*h)
  let demand := demandAt z F (rank s t B (clearing z A*h*r)) one D N
  have clocks := TerminalGainArchSharedClock.paid s x t I (succ demand) N
    sources.andE₁ sources.andE₂ large
  have fee : Γ ⊢[PRAAx] le D demand := le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right D (le_trans (Common.one_le_succ (num 9)) (le_add_right _ _)))
  exact le_trans (denominator_floor s x t B sources large hB)
    (le_trans fee (le_trans (le_succ_self _) clocks.andE₂.andE₂.andE₁))

/-- The fixed target dimension, counts and rational factors determine the
mesh. The selected rank, completed chart and powered norm are absent. -/
def chartMeshBudget (v k : PTm 1) (U : LiftComparison) (j : PTm 1) (g : SquareRatios) :=
  multiplierBudget (g.multiplier j) ((U.correction k).q v (nearRank cutoffCoordinate))

theorem chart_transfer_meshes (s : Inputs) (t B I Q r v : PTm 1) (a : Chart)
    (A : ProductData) (U : LiftComparison) (G : Family) (j : PTm 1) (g : SquareRatios)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hv : Γ ⊢[PRAAx] le one v)
    (funded : Γ ⊢[PRAAx] le (chartMeshBudget v A.count U j g) B) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let h := a.clearing
    let extra := succ (denominatorOf Q)
    let N := count z+extra
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let V := chartScale a z N D E M L
    Γ ⊢[PRAAx] transferMesh V (gammaRow a) (squareRow G j) (g.multiplier j) M one T ⋏
      transferMesh V (volumeRow a) (A.table z v) ((U.correction A.count).q v z.lifts) M v (T*v) := by
  intro x p z D h extra N c M L E T V
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ _) funded
  have floor := principal_mesh_floor s t B I (valuationClearing z h) h r
    (valuationRow z Q h r) extra sources large hB
  exact transfer_meshes V _ _ _ _ T (T*v) (le_trans funded floor) (le_refl one) hv

#print axioms principal_mesh_floor
#print axioms chart_transfer_meshes

end TerminalDeterminantProduct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
