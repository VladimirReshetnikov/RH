import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedTuple

/-! The signed sums use the padded row of common-denominator
numerators. Neither sum depends on the power used to scale the row. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def signedTotal (H R l : PTm 1) :=
  exactTupleSum a.p a.degree a.S H a.Q (clearedWords a.Q a.base a.records R)
    (a.factors H) a.words l

def signedSchur (H b R l : PTm 1) :=
  exactTwistSum a.p a.degree a.S H a.Q (a.commonFactor H b)
    (clearedWords a.Q a.base a.records R) (a.factors H) a.words l

theorem signed_total_at (H u R l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let q := pw a.p (succ H)
    let W := a.weights H u (clearRow R a.words)
    Γ ⊢[PRAAx] entry (a.total H W) l ≐ rem (signedWeight q (pw a.p u) (a.signedTotal H R l)) q :=
  exact_tuple_at a.p a.degree a.S H a.Q u (clearedWords a.Q a.base a.records R)
    (a.factors H) a.words l hp hl

theorem signed_schur_at (H b u R l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let q := pw a.p (succ H)
    let W := a.weights H u (clearRow R a.words)
    Γ ⊢[PRAAx] entry (a.schurSum H b W) l ≐ rem (signedWeight q (pw a.p u) (a.signedSchur H b R l)) q :=
  exact_twist_at a.p a.degree a.S H a.Q u (a.commonFactor H b) (clearedWords a.Q a.base a.records R)
    (a.factors H) a.words l hp (a.positive hp) hl

#print axioms signed_total_at
#print axioms signed_schur_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
