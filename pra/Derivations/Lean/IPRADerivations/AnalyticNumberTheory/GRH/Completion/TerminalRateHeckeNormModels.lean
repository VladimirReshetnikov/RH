import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeRawLevels
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAlgebraic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRowReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexNormHeights

/-! # Compare the two level models on the sample norm chart

The volume and auxiliary inputs share the degree, outer power,
prime range and level primes. The reserve on the lift rows has
no effect on the two comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalValuationColumn (chargesAt)
open SignedPrimeHeight (NormList LevelModel LiftComparison)
open SpreadRamifiedIndex (normChart)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (auxiliaryNorm volumeNorm)
open TerminalOriginalPrimeExponent (SourceData)

/-- The operators, local coordinates and two lists of algebraic factors. -/
structure NormModels where
  X : LevelModel
  Y : LevelModel
  U : LiftComparison
  T : PTm 2
  T' : PTm 2
  F : HeckeSlots
  H : HeckeSlots
  chain : NormList
  square : NormList

def localChart (o : SourceData) (P τ h r : PTm 1) (a : Data 1) (G V : PTm 2) :=
  (TerminalIndexNorm.input o P τ h (chargesAt G P) (chargesAt V P) a
    (TerminalIndexStack.powerBasis a.degree)).chart r

namespace NormModels

variable {Γ : List (Fm PTm 1)} (d : NormModels) (a : Data 1) (P q p m N : PTm 1)

def comparisonsAt (G V : PTm 2) (R : ZB) :=
  let D := a.degree
  let n := d.F.count
  let j := d.H.count
  let read := NormList.amountBoundAt d.X d.Y m D V
  let steps := d.chain.steps d.F.evaluation d.F.action d.F.exponents d.F.values d.X d.Y q p m n D P
  d.U.rawLevels d.X d.Y d.T d.T' R a.columnCount m (D*P) N read steps ⋏
    d.square.squaresAt d.H.evaluation d.H.action d.H.exponents d.H.values q p j D P G N

theorem on_local_chart (G V : PTm 2) (o : SourceData) (τ h r Z : PTm 1) (A : ProductData)
    (hd : Γ ⊢[PRAAx] le one a.degree) (hm : Γ ⊢[PRAAx] le two o.lifts)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let z := localChart o P τ h r a G V
    let W := d.U.forLevels d.X d.Y
    (Γ ⊢[PRAAx] d.comparisonsAt a P q p o.lifts (z.extent o) G V A.rows) →
    (Γ ⊢[PRAAx] W.matrices (volumeRow z) (A.padRows Z).rows a.columnCount o.lifts z.clearing
        (z.extent o) (d.F.evaluation.chainSlots d.F.action d.F.exponents d.F.values
          W.X W.Y q p o.lifts d.F.count z.clearing) ⋏
      d.H.evaluation.squareSlots d.H.action d.H.exponents (gammaRow z) d.H.values
        q p d.H.count z.clearing (z.extent o)) := by
  intro z W t
  have levels := d.U.levels_of_raw d.X d.Y hm t.andE₁
  have first := NormList.matrices_at d.U hd hq hp levels
  exact .andI (A.pad_matrices Z first) (NormList.square_slots_at hd t.andE₂)

def comparisons (R : ZB) :=
  d.comparisonsAt a P q p m N (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a)) R

theorem on_chart (o : SourceData) (τ h r Z : PTm 1) (A : ProductData)
    (hd : Γ ⊢[PRAAx] le one a.degree) (hm : Γ ⊢[PRAAx] le two o.lifts)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let z := normChart o P τ h r a
    let W := d.U.forLevels d.X d.Y
    (Γ ⊢[PRAAx] d.comparisons a P q p o.lifts (z.extent o) A.rows) →
    (Γ ⊢[PRAAx] W.matrices (volumeRow z) (A.padRows Z).rows a.columnCount o.lifts z.clearing
        (z.extent o) (d.F.evaluation.chainSlots d.F.action d.F.exponents d.F.values
          W.X W.Y q p o.lifts d.F.count z.clearing) ⋏
      d.H.evaluation.squareSlots d.H.action d.H.exponents (gammaRow z) d.H.values
        q p d.H.count z.clearing (z.extent o)) := by
  exact d.on_local_chart a P q p (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a))
    o τ h r Z A hd hm hq hp

#print axioms on_local_chart
#print axioms on_chart

end NormModels
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
