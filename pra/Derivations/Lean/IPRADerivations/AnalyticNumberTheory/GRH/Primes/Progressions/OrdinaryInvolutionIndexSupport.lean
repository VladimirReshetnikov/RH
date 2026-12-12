import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionIndexEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReadback

/-! The table used by the ordinary witness covers the source's
integer index exponents, with the actual source dimension, number
of translates and action power. This is an allowance for local
lattice changes. The local matrix inequalities are separate. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadGreedyScalar (translates)
open SpreadRamifiedOrbit (at_base count dimensions)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalIndexEffective (allPrimes bound)
open TerminalJoinNearBound (base)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)} (g : IndexProgram)
  (S : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)

def support :=
  let a := g.full
  let h := count a.blocks (succ a.interior) a.factors
  let k := count a.blocks a.interior a.factors
  let τ := translates S cutoffCoordinate t g.logScale a.dimension k
  allPrimes (g.sourceData S t) g.power τ h k

theorem covers (left : S.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold S t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd S.leftModulus (two*(S.twist+one)))
    (hB : Γ ⊢[PRAAx] le one g.logScale)
    (levels : Γ ⊢[PRAAx] g.full.levelTests (base S cutoffCoordinate t) g.levels) :
    Γ ⊢[PRAAx] g.support S t := by
  let x := cutoffCoordinate
  let w := g.sourceData S t
  let a := g.full
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) S.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (TerminalRateLevel.choose S x t g.logScale g.discriminant
    sources.andE₁ sources.andE₂ large orig div).andE₂.andE₂.andE₂
  have far := far_cutoff_guards S x t sources.andE₁ sources.andE₂ places
  have digits := TerminalIndexBinary.length g.logScale w.conductor w.far hB
    far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have basePos := at_base S x t sources.andE₁ sources.andE₂ places
  have shape := dimensions a.blocks a.interior a.factors (base S x t)
    levels.andE₂.andE₁ basePos levels.andE₂.andE₂.andE₂.andE₁ levels.andE₂.andE₂.andE₂.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le one w.baseLogDen := factorial_positive _
  have hD : Γ ⊢[PRAAx] le one (scale w) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive w.far))
      (Common.one_le_mul _ _ hF hF)
  have lifts : Γ ⊢[PRAAx] le one w.lifts := pw_one_le Common.one_le_two _
  exact bound w g.power _ _ _ digits shape.andE₂.andE₂.andE₂.andE₂.andE₂ win.andE₁ lifts hD

#print axioms covers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.IndexProgram
