import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleUnitMinor

/-! The prescribed pilot depends only on the near base. Install it before
the final mesh and prove its tracking test in each dominating theory. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item Exponents)
open TerminalLatticeSample (OrbitSample referenceAt unitPilot pilot_follows)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadRamifiedBudget (accuracy)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadOrthogonalProjector (gram)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V}

def pilot (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) :=
  unitPilot (accuracy (TerminalJoinNearBound.base s cutoffCoordinate t))

theorem pilot_tracks (p : OrbitSample s t) (A C : PTm 1) (c : ZT 1) (g v : Exponents)
    (degree : Γ ⊢[PRAAx] le one p.a.degree)
    (hb : Γ ⊢[PRAAx] le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t))
    (hr : Γ ⊢[PRAAx] (sample p A C (pilot s t) c g v).r ≐ one) :
    let X := pilot s t
    let q := sample p A C X c g v
    Γ ⊢[PRAAx] q.tracks zero X := by
  intro X q
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_pos) hb
  have ha : Γ ⊢[PRAAx] le one (accuracy b) :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) pos) pos
  exact pilot_follows (referenceAt q.data q.L q.r q.u q.i) _ _ _ (rows p A C X c g v)
    (columns p A C X c g v) ha
    (value p A C X c g v degree hb (le_congr (.eqRefl _) hr.eqSymm (le_refl one)))

theorem tracks (dom : dominates M x) (y : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    ∀ (p : OrbitSample s t) (A C : PTm 1) (c : ZT 1) (g v : Exponents),
      le one p.M ∈ theory M x → le one p.a.degree ∈ theory M x →
      (sample p A C (pilot s t) c g v).tracks zero (pilot s t) ∈ theory M x := by
  intro r s t p A C c g v hM degree
  have hr := rank dom y p A C (pilot s t) c g v hM degree
  have use := prepend degree <| prepend (dom.literal_base y) <| prepend hr
    (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (pilot_tracks p A C c g v (item use 0) (item use 1) (item use 2))

#print axioms pilot_tracks
#print axioms tracks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket
