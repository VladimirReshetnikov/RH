import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceRestrictedProduct

/-! The actual network and its supplied height bound. The slot
assignment is shared across all records and uses the original source
width. Each lifted coordinate carries precisely the p-power indexed by
the sum of the original row charges. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open MinorSource (records sites targets width)
open MinorAxis (setup)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def replayTables (H : PTm n) :=
  tables a.p a.degree a.S H a.m a.J a.directions a.marks a.counts a.forward
    a.inverse a.edges a.N a.r a.Q

def slotValues (H W b x : PTm n) :=
  let w := assignment a.p a.degree a.S H (replayTables a H) x a.Q b a.m
  charged (pw a.p (succ H)) a.degree (powers a.p W a.Q b) b a.Q w

def rawValue (H T b x : PTm n) :=
  rawProduct a.p a.degree a.S H a.directions x b a.m (sites T a.records a.Q)
    (targets T a.records a.Q) (width a.records a.Q)

def slotValue (H W T b x : PTm n) :=
  let d := width a.records a.Q
  filling a.p a.degree a.S H (slotValues a H W b x)
    (slotFilling b (sites T a.records a.Q) (targets T a.records a.Q) d) d

theorem record_replay (H W E V G C m b x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q) :
    let T := records a.records E V G C m a.Q b
    Γ ⊢[PRAAx] scaledCoordinates (pw a.p (succ H)) a.degree
      (pw a.p (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q))
      (rawValue a H T b x) (slotValue a H W T b x) := by
  intro T
  have eq := record_price a.p W a.records E V G C m a.Q b shape
  have layout := stacked_layout a.records E V G C m a.Q b shape
  exact scale_rewrite _ _ _ _ _ _ _ _ eq.eqSymm (.eqRefl _) (.eqRefl _)
    (restricted_filling a.p a.degree a.S H (powers a.p W a.Q b) a.m a.J a.directions
      a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q x
      (sites T a.records a.Q) (targets T a.records a.Q) b (width a.records a.Q)
      hp (a.positive hp) layout hb)

theorem record_coordinate (H W E V G C m b x l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C m a.Q b) a.records a.Q)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let T := records a.records E V G C m a.Q b
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    Γ ⊢[PRAAx] entry (slotValue a H W T b x) l ≐
      rem (pw a.p f * entry (rawValue a H T b x) l) (pw a.p (succ H)) :=
  scale_entry _ _ _ _ _ _ (record_replay a H W E V G C m b x hp hb shape) hl

#print axioms record_replay
#print axioms record_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
