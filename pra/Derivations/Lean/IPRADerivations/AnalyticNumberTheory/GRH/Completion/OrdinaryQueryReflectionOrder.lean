import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReflectedSamples

/-! The price and conjugation clocks do not read the compression matrix. Compute the final clocks first, form the reflection with those clocks, and install only that matrix on the unpriced sample. The two orders then agree by definition. -/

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

variable {Γ : List (Fm PTm 1)}

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable (p : OrbitSample s t) (L : Levels 1) (D A C X : PTm 1) (c : ZT 1) (g v : Exponents)

def clocksFrom (a : OrbitSample s t) : OrbitSample s t :=
  {p with rates := a.rates, b := a.b, V := a.V, spare := a.spare, L₀ := a.L₀}

def configureAt (b : OrbitSample s t) :=
  ((quoted b c g v).install b).configure C X

theorem configure_matrix (b : OrbitSample s t) (Q : PTm 1) :
    configureAt (s := s) (t := t) C X c g v {b with Q := Q} = {configureAt C X c g v b with Q := Q} := by
  rfl

theorem reflect_clocks (a : OrbitSample s t) :
    let u := (clocksFrom p a).reflectedSample L D A
    {clocksFrom (p.reflectedSample L D A) a with Q := u.Q} = u := by
  rfl

theorem clocks_eq (b : OrbitSample s t) :
    let q := configureAt C X c g v b
    q = clocksFrom b q := by
  rfl

def clocked : OrbitSample s t :=
  let b := p.reflectedSample L D A
  let q := ((quoted b c g v).install b).configure C X
  clocksFrom p q

def staged : OrbitSample s t :=
  let b := p.reflectedSample L D A
  let u := (clocked p L D A C X c g v).reflectedSample L D A
  {b with Q := u.Q}

theorem staged_eq :
    let w := clocked p L D A C X c g v
    let b := staged p L D A C X c g v
    ((quoted b c g v).install b).configure C X = w.reflectedSample L D A := by
  let b := p.reflectedSample L D A
  let q := configureAt C X c g v b
  let u := (clocksFrom p q).reflectedSample L D A
  exact (configure_matrix C X c g v b u.Q).trans
    ((congrArg (fun a : OrbitSample s t => ({a with Q := u.Q} : OrbitSample s t)) (clocks_eq C X c g v b)).trans
      (reflect_clocks p L D A q))

theorem staged_projection {M : PRAModel} {x : M.V}
    (hd : le one D ∈ theory M x) (h : le D p.K ∈ theory M x) :
    let w := clocked p L D A C X c g v
    projection (w.reflectedSample L D A) ∈ theory M x := by
  intro w
  have use := prepend h (prepend hd (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (.andI (w.reflected_shape L D A)
    (w.reflected_rows L D A (item use 1) (item use 0)))

#print axioms staged_eq
#print axioms staged_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
