import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSigned

/-! Feed a single sample mesh to the signed product formula.
The local probes determine the signed table, and the four rates
determine the two integers of the Archimedean estimate. The last
comparison is a reading on precisely these data. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalGramProducer (Rates)
open TerminalOriginalPrimeExponent (SourceData)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalAmountReserve (error)
open TerminalJoinNearBound (shortPosHalf shortNegHalf)
open TerminalSignedProducer (difference)
open TerminalSignedHeight (reading)

variable {Γ : List (Fm PTm 1)}

def allowance (s : Inputs) (n t M r dim dimR height gp gm : PTm 1) :=
  let vp := shortPosHalf s n t M r height gp (error s n t M r)
  let vm := shortNegHalf s n t M r gm
  difference s n t M r dim height vp vm gp gm (SpreadGreedyScalar.translates s n t M dim dimR) dimR

def rateReading (a : Data 1) (L r : PTm 1) (z : Rates) (s : SourceData) (P τ h k : PTm 1)
    (g w : PTm 2) (D extra : PTm 1) (v : ZT 1) :=
  let b := (localProducer s P τ h k r (fixed a L r) g w).chart r
  reading (signedTable b s r) (signedCutoff b s) b.clearing a.degree
    (pw (z.numerator a.columns r) a.degree) (pw (z.denominator a.columns r) a.degree) D extra v

/-- The signed table only uses the local fees and the original action.
Changing the basis used to verify the local tests preserves this table. -/
def withBasis (s : SourceData) (P τ h k r : PTm 1) (f : TerminalCorrectedGram.Data 1)
    (g w basis : PTm 2) : TerminalCorrectedProducer.Input :=
  {localProducer s P τ h k r f g w with basis := basis}

theorem scalar11_of_signed_basis (s : Inputs) (t M : PTm 1) (q R P : PTm 2)
    (dim d dimR f Z A B y height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (J V u i j l : PTm 1)
    (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1) (basis : PTm 2)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] SpreadGreedyScalar.data s cutoffCoordinate t M q R P dim d dimR f Z A B y)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) :
    let n := cutoffCoordinate
    let r := SpreadGreedyScalar.rank s n t M q R dim dimR y
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) → (Γ ⊢[PRAAx] frameChecks a L r b J V u i) →
    (Γ ⊢[PRAAx] (withBasis o F τ h k r (fixed a L r) g w basis).localTests r o) →
    (Γ ⊢[PRAAx] rateReading a L r z o F τ h k g w D extra (allowance s n t M r dim dimR height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n r field live dims hu upper frame places budget
  let x := fixed a L r
  let p := withBasis o F τ h k r x g w basis
  let c := p.chart r
  have v := ranks_on_grid a L r z b J V u i j l field live dims upper frame
  have norms := fixed_norms a L r z b u v.andE₁ dims hu upper
  have pos := dims.andE₂.andE₂.andE₂.andE₂
  have hd := field.andE₁
  exact TerminalSignedCeiling.scalar11_of_norm_reading s t M q R P dim d dimR f Z A B y height gp gm
    x.F (x.H r) (signedTable c o r) (c.extent o) c.clearing a.degree
    (pw (z.numerator a.columns r) a.degree) (pw (z.denominator a.columns r) a.degree) one D extra
    srcF srcG large hM obs hd (Common.one_le_mul _ _ hd hF)
    (pw_one_le (denominator_positive z _ _ pos) _) hD (scalar_rank x r v.andE₂)
    (signed_of_local o p r v.andE₂ places) (roots_at_rates x r z hd pos norms) budget

theorem scalar11_of_signed_frame (s : Inputs) (t M : PTm 1) (q R P : PTm 2)
    (dim d dimR f Z A B y height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (J V u i j l : PTm 1)
    (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] SpreadGreedyScalar.data s cutoffCoordinate t M q R P dim d dimR f Z A B y)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] charges o h k) :
    let n := cutoffCoordinate
    let r := SpreadGreedyScalar.rank s n t M q R dim dimR y
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) → (Γ ⊢[PRAAx] frameChecks a L r b J V u i) →
    (Γ ⊢[PRAAx] localCheck a L r o F τ h k g w u) →
    (Γ ⊢[PRAAx] rateReading a L r z o F τ h k g w D extra (allowance s n t M r dim dimR height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n r field live dims hu upper frame probes budget
  have places := at_places a L r o F τ h k g w u (source_of_field a L r field) hc probes
  exact scalar11_of_signed_basis s t M q R P dim d dimR f Z A B y height gp gm
    a L z b J V u i j l o F τ h k g w D extra
    (localProducer o F τ h k r (fixed a L r) g w).basis
    srcF srcG large hM obs hF hD field live dims hu upper frame places budget

#print axioms scalar11_of_signed_basis
#print axioms scalar11_of_signed_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
