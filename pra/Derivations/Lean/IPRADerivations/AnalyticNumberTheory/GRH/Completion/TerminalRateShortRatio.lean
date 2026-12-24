import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetCenter

/-! # The short column test with the factorial and period factors removed

Estimate the remaining rational ratio at a chosen pair of samples.
Its logarithmic upper bound only uses the total length, the center
sample, the overhead and the projection allowance. The principal
price reintroduces the row factors at the same level prime. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinalBase windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open Products (fact)
open RationalLogarithmRate (under under_congr)
open TerminalDeterminantProduct (columnWeight)
open TerminalGainArchBranchReserve (overhead)
open TerminalGainArchCofinal (level)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open TerminalRateCyclicSourceCap (afterSource)
open TerminalRateDiagramBalance (corrected under_of_corrected)
open TerminalRateDiagramPrice (numerator denominator at_price)
open TerminalRateDirection (periodAt)
open TerminalRateDirectionBalance (branch diagram)
open TerminalRateJetCenter (precision sample)
open TerminalRateJetPrice (centerPos centerNeg diagramClocks)

variable {Γ : List (Fm PTm 1)}

def shortRatio (s : Inputs) (x t D i j G a b : PTm 1) :=
  let z := data s x t one zero
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let p := level s x t D
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let S := boxes s x t
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let d := x*z.base*totalPlaceCount x
  let U := numerator (factorialProduct s x t) I D p E S h i
  let Y := denominator p E S d i
  corrected a b U Y E S G (overhead x z.lifts) (pw x (num 99)) (sample s j G)

theorem under_short (s : Inputs) (t B D M L i j G a b : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    (Γ ⊢[PRAAx] le (pw x (num 6)) M) →
    (Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L) →
    (Γ ⊢[PRAAx] le (M*succ (cofinalBase s x t)) L) →
    (Γ ⊢[PRAAx] diagramClocks s x t D M L) →
    (Γ ⊢[PRAAx] le (piPrecision s x) i) →
    (Γ ⊢[PRAAx] le (precision x) j) →
    (Γ ⊢[PRAAx] le (unit (precision x)) G) →
    (Γ ⊢[PRAAx] shortRatio s x t D i j G a b) →
    (Γ ⊢[PRAAx] under a b (columnWeight s L) (afterSource s t B D M L)) := by
  intro x mesh later base clocks hi hj hg cap
  let p := level s x t D
  let z := data s x t B p
  let m := z.lifts
  let r := auxiliaryRank x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)
  let S := boxes s x t
  let h := f*m*pw r (num 8)
  let d := x*z.base*totalPlaceCount x
  let n := f*m*finalRank z.rank m r
  let U := numerator (factorialProduct s x t) I D p E S h i
  let Y := denominator p E S d i
  let R := diagram s x t B D M L
  let cp := centerPos s x t L
  let cn := centerNeg s x t L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have portion := (TerminalGainArchPlacePartition.cofinal s x t places srcF.andE₁ six).andE₂
  have count := (cofinal_count_bounds s x t places srcF.andE₁ six).andE₁
  have he : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two count
  have hr : Γ ⊢[PRAAx] le one (pw x (num 6)) :=
    pw_one_le (le_trans (Common.one_le_succ (num 3))
      (TerminalGainCofinalSource.geometry s x t B p srcF srcG places hB).andE₁) _
  have hm := le_trans hr mesh
  have log := (TerminalRateCyclicSourceCap.cofinal s x t B p M L srcF srcG large hB hm base).andE₁
  have center := TerminalRateJetCenter.at_sample s x t L j G places srcG later hj hg
  dsimp only [diagramClocks] at clocks
  ipra_rcases clocks as ⟨hI,hD,hp,fr,fi,fd,fp,fP,fQ,eq⟩
  ipra_rcases cofinal s x t B p zero zero srcF srcG six places hB as ⟨len,slots,lev,ok⟩
  have row := factors s x t B D M L hm portion ok fr
  have paid := at_price (factorialProduct s x t) I D p E S h d n R (factorialSum s x t M L)
    (periodAt s x t D M L) M L cp cn (TerminalRateJetPi.exponent s x) i hm hI hD hp hi fi fd fp
    fP fQ row.andE₂ row.andE₁ eq
  have price := under_of_corrected a b U Y M F R E S n h d (logNum M F p) cp cn
    (pw x (num 6)) G (overhead x m) (pw x (num 99)) f (x*z.base) (logNum M F z.base)
    (sample s j G) he hr (factorial_positive _) (le_trans (unit_positive _) hg) mesh
    (le_trans (by ipra_le!) log) len slots lev center.andE₂ paid cap
  refine under_congr (Common.one_le_mul _ _ he (factorial_positive L))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_ price
  dsimp only [afterSource,TerminalRateCyclicSourceCap.residual,branch,d,h,x,p,z,f,m,r,F,E,R]
  ipra_ring

#print axioms under_short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
