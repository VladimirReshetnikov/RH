import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceCredit

/-! Use the selected rank twice, in the orbit target and in the
multiplicity of the rounded source gains. This fixes the archimedean
ceiling used by the determinant bound and pays its price. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalProjectorComparison

open_ipra
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadGramEntries (Coordinates)
open SpreadGramOrbit (moment)
open SpreadProjectorGram (numerator)
open SpreadStackProjector (coefficients)
open SpreadRestrictedTranslate (restricted input)
open SpreadGreedyStack (rankBody score)
open SpreadRamifiedOrbit (count)
open TerminalOrbitCeiling (Data target selected)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOrbitComparison (Columns)

structure Stack where
  coordinates : Coordinates
  entry : PTm 3
  reference : PTm 2
  perm : PTm 2
  inverse : PTm 2
  lastGroup : PTm 1
  dimension : PTm 1
  blocks : PTm 1
  interior : PTm 1
  factors : PTm 1
  scale : PTm 1
  parameter : PTm 1

def Stack.columns (a : Stack) : Columns :=
  let d := count a.blocks (succ a.interior) a.factors
  let y := input a.lastGroup a.dimension a.blocks a.interior a.factors a.parameter
  let T := restricted a.entry
  ⟨score T,rankBody T,numerator (coefficients T) a.coordinates (SpreadStackProjector.scale T),
    a.dimension,a.blocks,a.interior,a.factors,a.scale,moment a.reference d y,y⟩

structure Norm where
  F : PTm 1
  G : PTm 1
  power : PTm 1
  degree : PTm 1
  denominator : PTm 1
  weights : SourceData

def Norm.ceiling (w : Norm) (r : PTm 1) (b : ZT 1) : Data :=
  TerminalGainCeiling.chosen w.F w.G w.power w.degree w.denominator
    (TerminalSourceGain.copiesAt w.weights r) (TerminalSourceCredit.count w.weights) b

variable {Γ : List (Fm PTm 1)}

theorem Norm.price (w : Norm) (r : PTm 1) (b : ZT 1)
    (h : Γ ⊢[PRAAx] (w.ceiling r b).guards) :
    Γ ⊢[PRAAx] (w.ceiling r b).price b :=
  TerminalGainCeiling.price w.F w.G w.power w.degree w.denominator _ _ _
    h.andE₂.andE₁ h.andE₁ h.andE₂.andE₂

variable (S : Inputs) (t M : PTm 1) (a : Stack) (w : Norm)

def data := w.ceiling (selected S t M a.columns) (target S t M a.columns zero zero zero)

def placeChecks :=
  let z := data S t M a w
  le one M ⋏
    SpreadProjectorOrbit.checks S cutoffCoordinate t M a.coordinates a.entry
      a.reference a.perm a.inverse a.lastGroup a.dimension a.blocks a.interior a.factors
      a.scale a.parameter ⋏
    z.guards ⋏ z.nonzero ⋏ z.determinant ⋏ z.places

theorem orbit_of_places
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] placeChecks S t M a w) :
    Γ ⊢[PRAAx] TerminalOrbitComparison.checks S t M a.columns (data S t M a w).height
      zero zero zero := by
  let z := data S t M a w
  unfold placeChecks at h
  ipra_rcases h as ⟨hM,stack,guards,nz,cap,places⟩
  have obs := SpreadProjectorOrbit.orbit S cutoffCoordinate t M a.coordinates a.entry
    a.reference a.perm a.inverse a.lastGroup a.dimension a.blocks a.interior a.factors
    a.scale a.parameter sources.andE₁ sources.andE₂ large stack
  have arch := z.estimates (target S t M a.columns zero zero zero) guards.andE₂.andE₂ cap
    (w.price _ _ guards)
  exact .andI hM (.andI obs (.andI guards.andE₁ (.andI guards.andE₂.andE₁
    (.andI arch.andE₁ (.andI guards.andE₂.andE₂ (.andI nz (.andI places arch.andE₂)))))))

#print axioms orbit_of_places

def checks (W : PTm 1) :=
  let z := data S t M a w
  le one M ⋏
    SpreadProjectorOrbit.checks S cutoffCoordinate t M a.coordinates a.entry
      a.reference a.perm a.inverse a.lastGroup a.dimension a.blocks a.interior a.factors
      a.scale a.parameter ⋏
    z.guards ⋏ z.nonzero ⋏ z.determinant ⋏ z.latticeTests W

theorem orbit (W : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] checks S t M a w W) :
    Γ ⊢[PRAAx] TerminalOrbitComparison.checks S t M a.columns (data S t M a w).height
      zero zero zero := by
  let z := data S t M a w
  unfold checks at h
  ipra_rcases h as ⟨hM,stack,guards,nz,cap,localTests⟩
  have places : Γ ⊢[PRAAx] z.places :=
    TerminalLocalLattice.signed _ _ _ _ _ _ nz localTests
  exact orbit_of_places S t M a w sources large
    (.andI hM (.andI stack (.andI guards (.andI nz (.andI cap places)))))

#print axioms orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalProjectorComparison
