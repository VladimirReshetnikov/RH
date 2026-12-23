import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicNormProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePooledGeometry
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIndexIntroduction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLocalErrors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePooledThreshold
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUniformBudget

/-! # A common local error for every lift of the ordinary determinant

The two constant families leave an allowance proportional to the
far cutoff. Use it for the valuation of the finite group order and
one dyadic rounding, with no change in the comparison price. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (LocalErrors Scale allIndices allIndices_of_indexed atIndex balancedBudget
  balanced_uniform_extra of_allIndices pooledTable row)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (ResidualRows flatFactor pooledA pooledC pooledZ)

variable {Γ : List (Fm PTm 1)}

def ordinaryErrors (z : SourceData) (v q₁ q₂ : PTm 1) : LocalErrors :=
  let r := auxiliaryRank cutoffCoordinate
  ⟨flatFactor q₁ q₂ r z.placeCount zero,pooledZ z.lifts r v,pooledA r z.placeCount,
    pooledC z.lifts r z.rank v⟩

namespace DyadicLift

variable (F : DyadicLift)

def pooled (d : LocalErrors) (h : PTm 1) : DyadicLift :=
  { F with rows := pooledTable F.rows d.order h d.copies d.exponent d.remainder }

/-- Before adding the uniform error, the only real allowance used
here is the one for rounding the positive ratios. -/
def originalTests (z : SourceData) (S : Scale) (β J Y v : PTm 1) :=
  let n := quo z.rank two
  let r := auxiliaryRank cutoffCoordinate
  let h := ResidualRows.comparisonPrice S z.placeCount z.lifts z.base r β v
  let A := F.residual
  allIndices z.lifts (A.tests S.index (atIndex n) (atIndex β) (atIndex J) (atIndex Y) ⋏
    balancedBudget S.index (A.adjusted S F.cost zero n v)
      (row (uniform F.rows one) one) (A.primeSum (atIndex n)) (atIndex v) h)

private theorem adjustment_room (S : Scale) (N n v : PTm 1) :
    Γ ⊢[PRAAx] zle (F.residual.adjusted S F.cost N n v + ZT.ofNat (S.index.K*atIndex (v*N)))
      (F.residual.adjusted S F.cost zero n v) := by
  ipra_zle [ResidualRows.adjusted,Scale.index,atIndex,scalarAt,PTm.subst_zero,PTm.subst_mul] 0

theorem pooled_tests (z : SourceData) (S : Scale) (β J Y v : PTm 1)
    (d : LocalErrors) (M L K : PTm 1) (hw : S.w = column M L) (hf : S.F = fact L)
    (bounds : Γ ⊢[PRAAx] d.fits K v z.far) (h : Γ ⊢[PRAAx] F.originalTests z S β J Y v) :
    Γ ⊢[PRAAx] (F.pooled d S.c).tests z S β J Y v := by
  dsimp only [originalTests] at h
  have old := of_allIndices h
  have extra := d.total_le S M L K v z.far hw hf bounds
  have room := F.adjustment_room (Γ := SignedPrimeHeight.indexed Γ z.lifts) S z.far (quo z.rank two) v
  have paid := balanced_uniform_extra (s := S) (E := d.fee S.c) (R := F.rows)
    z.lifts (v*z.far) old.andE₂ extra room
  exact allIndices_of_indexed (.andI old.andE₁ paid)

#print axioms pooled_tests

end DyadicLift
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
