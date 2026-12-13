import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftMatrix

/-! A record selects a source site, heights and direction indices,
the common row, and a basis coordinate. The edge always comes from
the original ordered list of coupling labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dirSite (w : PTm n) := fstT (fstT (fstT w))
def dirHeight (w : PTm n) := sndT (fstT (fstT w))
def dirIndex (w : PTm n) := fstT (sndT (fstT w))
def dirRow (w : PTm n) := sndT (sndT (fstT w))
def partnerHeight (w : PTm n) := fstT (fstT (sndT w))
def partnerIndex (w : PTm n) := sndT (fstT (sndT w))
def dirCoordinate (w : PTm n) := sndT (sndT w)

ipra_subst dirSite
ipra_subst dirHeight
ipra_subst dirIndex
ipra_subst dirRow
ipra_subst partnerHeight
ipra_subst partnerIndex
ipra_subst dirCoordinate

def indicesAdmissible (Q N F w : PTm n) :=
  lt (dirSite w) Q ⋏
    lt (dirHeight w) N ⋏ lt (dirIndex w) (succ (dirHeight w)) ⋏
    lt (partnerHeight w) N ⋏ lt (partnerIndex w) (succ (partnerHeight w)) ⋏
    lt (dirCoordinate w) F
ipra_subst indicesAdmissible

def indexedGrade (p F S m J N U M K A B E r e w D I : PTm n) :=
  pairingGrade p F S m J N U M K A B E r (dirSite w) e (dirHeight w) (dirIndex w)
    (partnerHeight w) (partnerIndex w) (dirRow w) D I
ipra_subst indexedGrade

def indexedPairing (p F S H m J N U M K A B E r e w : PTm n) :=
  pairingInput p F S H m J N U M K A B E r (dirSite w) e (dirHeight w) (dirIndex w)
    (partnerHeight w) (partnerIndex w) (dirCoordinate w)
ipra_subst indexedPairing



end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
