import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitDiscrepancy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRawEntries

/-! Use only scalar differences of actual packet amplitudes at the chosen ordinary source. Both the principal scale and the identity for the signed discrepancy follow from the source guards. -/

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
open TerminalLatticeSample (identifies)
open TerminalRateAccount (entries determinants budget)
open RHEndpointUnit (cutoff)
open TerminalLatticeSample.OrbitSample (accuracyAt residueDiff nine)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (Links amplitudes principal packet price sixth)
open SpreadPacketProjection (rawCost rawDifference small allowance raw_moment)
open SpreadPacketAction (sourceOperator)

variable {Γ : List (Fm PTm 1)}

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {M : PRAModel} {x : M.V}

def raw (p : OrbitSample s t) (L : Levels 1) (index v : PTm 2) (J H : PTm 1)
    (Ω : Set (Fm PTm 1)) :=
  let u := p.residue L
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  let k := accuracy b*accuracy b
  let d := p.d
  ∀ g i : PTm 1, lt g (J+H) ∈ Ω → lt i (d*d) ∈ Ω →
    small (rawCost k (allowance ((sixth b*sixth b)*((J+H)*(d*d))) (J*d)))
      (rawDifference (amplitudes u.ambientPacket index) (principal (sourceOperator v))
        d k (packet u.R d u.inner) (pairT d (p.sourceKey L)) g i) ∈ Ω

theorem source_scale
    (left : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (right : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    Γ ⊢[PRAAx] le one (accuracy b*accuracy b) := by
  intro b
  have hb := nine (s := s) (t := t) left right large
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_pos) hb
  have scale : Γ ⊢[PRAAx] le one (accuracy b) :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) pos) pos
  exact Common.one_le_mul _ _ scale scale

theorem moment_of_raw (p : OrbitSample s t) (L : Levels 1) (index v : PTm 2) (J H : PTm 1)
    (left : source s.leftModulus s.twist ∈ theory M x)
    (right : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ theory M x)
    (h : raw p L index v J H (theory M x)) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    SpreadPacketProjection.momentEntries (p.discrepancy L index v J H b) J H p.d b (theory M x) := by
  intro b
  let u := p.residue L
  have use := prepend large (prepend right (prepend left (by simp [Uses] : Uses (theory M x) [])))
  have hk := close (maximal M x) use (source_scale (s := s) (t := t)
    (item use 2) (item use 1) (item use 0))
  exact raw_moment (amplitudes u.ambientPacket index) (principal (sourceOperator v)) J H p.d b _
    (packet u.R p.d u.inner) (pairT p.d (p.sourceKey L)) (maximal M x) hk h

#print axioms source_scale
#print axioms moment_of_raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
