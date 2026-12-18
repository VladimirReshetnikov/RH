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
open TerminalJoinNearBound (shortPosHalf shortNegHalf rankFraction translateCount near_scalar_at_short_halves)
open TerminalSignedProducer (difference)
open TerminalSignedHeight (reading)

variable {Γ : List (Fm PTm 1)}

def countedAllowance (s : Inputs) (n t M r dim dimR count height gp gm : PTm 1) :=
  let vp := shortPosHalf s n t M r height gp (error s n t M r)
  let vm := shortNegHalf s n t M r gm
  difference s n t M r dim height vp vm gp gm count dimR

def allowance (s : Inputs) (n t M r dim dimR height gp gm : PTm 1) :=
  countedAllowance s n t M r dim dimR (SpreadGreedyScalar.translates s n t M dim dimR) height gp gm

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

/-- The two correction rows may have either sign. The index and the
local basis are the ones used to check the action on this sample. -/
structure SignedRows where
  power : PTm 1
  basis : PTm 2
  index : ZB
  gamma : ZB
  volume : ZB

def SignedRows.input (f : SignedRows) (a : Data 1) (L r : PTm 1) : TerminalCorrectedProducer.Input :=
  ⟨fixed a L r,f.power,f.basis,f.index,f.gamma,f.volume⟩

def SignedRows.observation (f : SignedRows) (a : Data 1) (L r : PTm 1) (z : Rates)
    (s : SourceData) (D extra : PTm 1) (v : ZT 1) :=
  let c := (f.input a L r).chart r
  reading (signedTable c s r) (signedCutoff c s) c.clearing a.degree
    (pw (z.numerator a.columns r) a.degree) (pw (z.denominator a.columns r) a.degree) D extra v

/-- The exact rank certificate is independent of the grid for the upper bound. -/
theorem scalar11_of_ranked_rows (s : Inputs) (t M r dim dimR count height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (u : PTm 1)
    (o : SourceData) (f : SignedRows) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hF : Γ ⊢[PRAAx] le one f.power) (hD : Γ ⊢[PRAAx] le one D) :
    let n := cutoffCoordinate
    (Γ ⊢[PRAAx] le one r) → (Γ ⊢[PRAAx] le r dim) →
    (Γ ⊢[PRAAx] rankFraction s n t r dim) → (Γ ⊢[PRAAx] translateCount s n t M count dimR dim) →
    (Γ ⊢[PRAAx] admissible a) → (Γ ⊢[PRAAx] (fixed a L r).full r) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) →
    PlaceProof Γ o (f.input a L r) r →
    (Γ ⊢[PRAAx] f.observation a L r z o D extra (countedAllowance s n t M r dim dimR count height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n hr fit frac taken ha full dims hu upper places budget
  let x := fixed a L r
  let p := f.input a L r
  let c := p.chart r
  have norms := fixed_norms a L r z b u ha dims hu upper
  have pos := dims.andE₂.andE₂.andE₂.andE₂
  have hd := ha.andE₁
  have hv := pw_one_le (denominator_positive z a.columns r pos) a.degree
  have nz := TerminalSignedCeiling.nonzero_of_rank x.F (x.H r) a.degree (scalar_rank x r full)
  have arch := TerminalSignedCeiling.archimedean_of_roots x.F (x.H r) a.degree c.clearing _ _ one
    hd hv (roots_at_rates x r z hd pos norms)
  ipra_rcases TerminalAmountReserve.allowances s n t M r srcF srcG large hM hr as ⟨he,reserve,lev⟩
  exact near_scalar_at_short_halves s n t M r dim height gp gm _ _ _ count dimR
    srcF srcG large hM hr fit frac taken reserve lev
    (TerminalSignedProducer.long_budget s n t M r dim height _ _ gp gm count dimR
      (x.q r) (signedTable c o r) (c.extent o) c.clearing a.degree _ _ D extra
      hd (Common.one_le_mul _ _ hd hF) hv hD he nz (places full) arch budget)

/-- Use the rank and translate count certified by a single selection. -/
theorem scalar11_of_signed_rows (s : Inputs) (t M r dim dimR count height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (J V u i j l : PTm 1)
    (o : SourceData) (f : SignedRows) (D extra : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hF : Γ ⊢[PRAAx] le one f.power) (hD : Γ ⊢[PRAAx] le one D) :
    let n := cutoffCoordinate
    (Γ ⊢[PRAAx] le one r) → (Γ ⊢[PRAAx] le r dim) →
    (Γ ⊢[PRAAx] rankFraction s n t r dim) → (Γ ⊢[PRAAx] translateCount s n t M count dimR dim) →
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) → (Γ ⊢[PRAAx] frameChecks a L r b J V u i) →
    PlaceProof Γ o (f.input a L r) r →
    (Γ ⊢[PRAAx] f.observation a L r z o D extra (countedAllowance s n t M r dim dimR count height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n hr fit frac taken field live dims hu upper frame places budget
  have v := ranks_on_grid a L r z b J V u i j l field live dims upper frame
  exact scalar11_of_ranked_rows s t M r dim dimR count height gp gm a L z b u o f D extra
    srcF srcG large hM hF hD hr fit frac taken v.andE₁ v.andE₂ dims hu upper places budget

/-- Use the rank and translate count certified by a single selection. -/
theorem scalar11_of_counted_basis (s : Inputs) (t M r dim dimR count height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins) (J V u i j l : PTm 1)
    (o : SourceData) (F τ h k : PTm 1) (g w : PTm 2) (D extra : PTm 1) (basis : PTm 2)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) :
    let n := cutoffCoordinate
    (Γ ⊢[PRAAx] le one r) → (Γ ⊢[PRAAx] le r dim) →
    (Γ ⊢[PRAAx] rankFraction s n t r dim) → (Γ ⊢[PRAAx] translateCount s n t M count dimR dim) →
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) → (Γ ⊢[PRAAx] frameChecks a L r b J V u i) →
    (Γ ⊢[PRAAx] (withBasis o F τ h k r (fixed a L r) g w basis).localTests r o) →
    (Γ ⊢[PRAAx] rateReading a L r z o F τ h k g w D extra (countedAllowance s n t M r dim dimR count height gp gm)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n hr fit frac taken field live dims hu upper frame localData
  let f : SignedRows := ⟨F,basis,TerminalIndexTable.table o F (τ*k),ZB.ofNat g,ZB.ofNat w⟩
  exact scalar11_of_signed_rows s t M r dim dimR count height gp gm a L z b J V u i j l o f
    D extra srcF srcG large hM hF hD hr fit frac taken field live dims hu upper frame
    (places_of_local o (f.input a L r) r localData)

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
  ipra_rcases SpreadGreedyScalar.selection s n t M q R P dim d dimR f Z A B y
    srcF srcG large hM obs as ⟨frac,hr,fit,taken⟩
  exact scalar11_of_counted_basis s t M r dim dimR (SpreadGreedyScalar.translates s n t M dim dimR)
    height gp gm a L z b J V u i j l o F τ h k g w D extra basis srcF srcG large hM hF hD
    hr fit frac taken field live dims hu upper frame places budget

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

#print axioms scalar11_of_ranked_rows
#print axioms scalar11_of_signed_rows
#print axioms scalar11_of_counted_basis
#print axioms scalar11_of_signed_basis
#print axioms scalar11_of_signed_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
