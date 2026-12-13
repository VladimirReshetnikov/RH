import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedIdentity

/-! Install signed prices and a conjugation certificate on a reflected sample. Its final projection has the required dimensions and Gram identities for every generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item row Tests quoted Exponents)
open TerminalLatticeSample (OrbitSample localCheck fieldInput liveEntries)
open TerminalSourceFamilyTable (familyAt tableSize)
open TerminalModelNumerals (Generated)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open SpreadGreedyScalar (translates)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalPrimeRecurrence (choices)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry identity_at)
open SpreadPacketAction (Levels)

variable {Γ : List (Fm PTm 1)}

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}

def projection (p : OrbitSample s t) :=
  shape p.Q p.a.columns p.R ⋏ coisometry p.Q p.a.columns p.R

theorem reflected_projection (p : OrbitSample s t) (L : Levels 1) (D A C X : PTm 1)
    (c : ZT 1) (g v : Exponents) (hd : le one D ∈ theory M x) (h : le D p.K ∈ theory M x) :
    let b := p.reflectedSample L D A
    let q := ((quoted b c g v).install b).configure C X
    projection q ∈ theory M x := by
  intro b q
  have use := prepend h (prepend hd (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (.andI (p.reflected_shape L D A)
    (p.reflected_rows L D A (item use 1) (item use 0)))

theorem projection_columns (p : OrbitSample s t) (i : PTm 1)
    (sq : projection p ∈ theory M x) (hi : lt i p.a.columns ∈ theory M x) :
    (length (entry p.Q i) ≐ p.R) ∈ theory M x := by
  have use := prepend hi (prepend sq (by simp [Uses] : Uses (theory M x) []))
  refine close (maximal M x) use ?_
  have bound := item use 0
  have rows := (item use 1).andE₁.andE₂
  ipra_elim rows at i with [bound] using [subst_length,subst_entry]

#print axioms reflected_projection
#print axioms projection_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
