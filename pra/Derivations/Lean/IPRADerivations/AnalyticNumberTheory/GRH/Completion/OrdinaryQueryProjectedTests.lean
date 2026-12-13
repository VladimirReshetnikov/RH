import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReflectedGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitProjected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableScreen

/-! Build the ordinary account from a projected orbit, a coisometry and basis changes at the residual primes. The two scalar rows and all clock parameters use the actual configured sample. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open TerminalStable (changes local_of_changes)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry identity_at)
open SpreadPacketAction (Levels)
open TerminalLatticeSample (identifies)
open TerminalRateAccount (entries determinants budget)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}

def selected (p : OrbitSample s t) :=
  translates s cutoffCoordinate t p.M p.a.columns p.m

def original (p : OrbitSample s t) :=
  data s cutoffCoordinate t p.M (fieldPrime s t)

def remaining (p : OrbitSample s t) (F : PTm 1) :=
  changes (original p) F (selected p) (two*p.m) p.m p.r p.data p.L

def costs (p : OrbitSample s t) (F : PTm 1) (c : ZT 1) (g v : Exponents) :=
  let o := original p
  let z := TerminalRateAccount.chart p.data p.L p.r o F (selected p) (two*p.m) p.m
    (row o F one) (row o F p.a.columns)
  TerminalRateAccount.checks s t p.M (fieldDiscriminant s) p.r p.a.columns z p.S p.q p.l c g v

structure Screen (p : OrbitSample s t) (H F : PTm 1) (Ω : Set (Fm PTm 1)) : Prop where
  hM : le one p.M ∈ Ω
  orbit : p.projectedOrbit H ∈ Ω
  cellIndex : lt p.l (tableSize p.S) ∈ Ω
  occupied : le one (length (familyAt p.S p.q p.l)) ∈ Ω
  support : le one p.a.support ∈ Ω
  hF : le one F ∈ Ω
  group : le one p.a.group ∈ Ω
  field : fieldInput p.data p.L p.r ∈ Ω
  live : ∃ j l : PTm 1, liveEntries p.data p.L p.r j l ∈ Ω
  label : lt p.i p.a.degree ∈ Ω
  primes : remaining p F Ω

theorem dominates.projected_tests (dom : dominates M x) (gen : Generated M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    let Ω := theory M x
    ∀ (p : OrbitSample s t) (H F : PTm 1) (c : ZT 1) (g v : Exponents),
      projection p ∈ Ω → Screen p H F Ω → costs p F c g v ∈ Ω →
      ∃ u : Tests s t Ω p (fieldPrime s t) (two*p.m) p.m,
        u.τ = selected p ∧ assignedRows u ∧ localCosts u c g v ∈ Ω := by
  intro r s t Ω p H F c g v sq h paid
  obtain ⟨j,l,live⟩ := h.live
  let o := original p
  have probe := local_of_changes o F (selected p) (two*p.m) p.m p.r p.data p.L p.u gen
    (dom.valid_source y p.M (fieldPrime s t) h.hM) (dom.fieldWindow y p.M).1 h.field.1 h.primes
  have orth : coisometry p.Q p.a.columns p.R ∈ Ω := sq.2
  refine ⟨⟨SpreadProjectedOrbit.numerator p.T,p.a.columns*p.projectedScale H,p.projectedMoment H,
    j,l,F,selected p,row o F one,row o F p.a.columns,h.hM,h.orbit,h.cellIndex,h.occupied,
    h.support,h.hF,h.group,sq.1.1,(fun i => projection_columns p i sq),?_,h.field,live,h.label,probe⟩,
    rfl,⟨rfl,rfl⟩,paid⟩
  intro i j hi hj
  have use := prepend hj (prepend hi (prepend orth (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) use (identity_at _ _ i j (item use 2) (item use 1) (item use 0))

#print axioms dominates.projected_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
