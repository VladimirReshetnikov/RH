import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCeiling

/-! Use the same frame and upper estimates at the greedy rank in the
cutoff eleven product formula. The local certificates and finite place
budget are still inputs. The exponent uses the actual column count. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open RationalMonicFiniteHeight (primeCertificates)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalGramProducer (Rates)
open TerminalJoinNearBound (loss shortPosHalf shortNegHalf)
open TerminalJoinCeiling (scalarFullRank archimedeanRootCap finitePlaceBudget)
open TerminalJoinPayments (coverageCutoff upperReserve ceilingAllowance)

variable {Γ : List (Fm PTm 1)}

theorem rank_and_cap (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
    (J V u i j l Dc pCap : PTm 1) (alpha epsilon : ZT 1)
    (hd : Γ ⊢[PRAAx] le one Dc)
    (f : Γ ⊢[PRAAx] fieldInput a L r) (t : Γ ⊢[PRAAx] liveEntries a L r j l)
    (d : Γ ⊢[PRAAx] dimensions a r z)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u)
    (c : Γ ⊢[PRAAx] frameChecks a L r b J V u i)
    (pay : Γ ⊢[PRAAx] withinCeiling (fixed a L r) r z Dc a.columns pCap alpha epsilon) :
    let y := fixed a L r
    Γ ⊢[PRAAx] scalarFullRank y.F (y.H r) a.degree ⋏
      archimedeanRootCap y.F (y.H r) a.degree one Dc a.columns r pCap alpha epsilon := by
  have h := ranks_on_grid a L r z b J V u i j l f t d e c
  have n := fixed_norms a L r z b u h.andE₁ d hu e
  exact .andI (scalar_rank (fixed a L r) r h.andE₂)
    (root_cap (fixed a L r) r z Dc a.columns pCap alpha epsilon f.andE₁ hd
      d.andE₂.andE₂.andE₂.andE₂ n pay)

theorem scalar11_of_frame (s : Inputs) (t M : PTm 1) (q R P : PTm 2)
    (dim d dimR f Z A B y height gp gm : PTm 1)
    (a : Data 1) (L : PTm 1) (z : Rates) (b : Margins)
    (J V u i j l T W S Dc pCap : PTm 1) (alpha epsilon : ZT 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hM : Γ ⊢[PRAAx] le one M)
    (obs : Γ ⊢[PRAAx] SpreadGreedyScalar.data s cutoffCoordinate t M q R P dim d dimR f Z A B y)
    (hS : Γ ⊢[PRAAx] le one S) (hDc : Γ ⊢[PRAAx] le one Dc) :
    let n := cutoffCoordinate
    let r := SpreadGreedyScalar.rank s n t M q R dim dimR y
    let τ := SpreadGreedyScalar.translates s n t M dim dimR
    let x := fixed a L r
    (Γ ⊢[PRAAx] fieldInput a L r) → (Γ ⊢[PRAAx] liveEntries a L r j l) →
    (Γ ⊢[PRAAx] dimensions a r z) → (Γ ⊢[PRAAx] le (grid a L r z b) u) →
    (Γ ⊢[PRAAx] estimates a L r z b u) → (Γ ⊢[PRAAx] frameChecks a L r b J V u i) →
    (Γ ⊢[PRAAx] withinCeiling x r z Dc a.columns pCap alpha epsilon) →
    (Γ ⊢[PRAAx] primeCertificates x.F (x.H r) T W
      (coverageCutoff x.F (x.H r) S a.degree) S a.degree) →
    (Γ ⊢[PRAAx] finitePlaceBudget s n t M (loss s n t M) r dim height
      (shortPosHalf s n t M r height gp (upperReserve s n t M r two))
      (shortNegHalf s n t M r gm) gp gm τ dimR T (coverageCutoff x.F (x.H r) S a.degree)
      S a.degree Dc (ceilingAllowance Dc a.columns r pCap alpha epsilon) a.columns alpha epsilon) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t M) := by
  intro n r τ x field live dims hu upper checks pay places finitePaid
  have h := rank_and_cap a L r z b J V u i j l Dc pCap alpha epsilon hDc
    field live dims hu upper checks pay
  exact TerminalJoinGreedy.scalar11_of_greedy_ceiling s t M q R P dim d dimR f Z A B y
    height gp gm x.F (x.H r) T W S a.degree one Dc a.columns pCap alpha epsilon
    srcF srcG large hM obs field.andE₁ hS hDc h.andE₁ places h.andE₂ finitePaid

#print axioms rank_and_cap
#print axioms scalar11_of_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
