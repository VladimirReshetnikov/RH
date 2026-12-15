import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedSchur
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraEstimate

/-! Use the same higher-precision replay for the signed Schur sum and
the column jet. Nonvanishing and the comparison use the lower modulus. -/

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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem signed_schur_difference (H b u R l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let W := a.weights (succ H) u (clearRow R a.words)
    let z := entry (a.schurSum (succ H) b W) l
    let t := a.signedSchur (succ H) b R l
    Γ ⊢[PRAAx] dvd (pw a.p (succ H)) (zabs (ZT.ofNat z - ZT.ofNat (pw a.p u)*t)) :=
  extra_signed_difference _ _ _ _ _ hp (a.signed_schur_at (succ H) b u R l hp hl)

theorem signed_schur_live (H b u R l : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (live : let W := a.weights (succ H) u (clearRow R a.words)
      Γ ⊢[PRAAx] neg (rem (entry (a.schurSum (succ H) b W) l) (pw a.p (succ H)) ≐ zero)) :
    Γ ⊢[PRAAx] neg (dvd (pw a.p (succ H)) (pw a.p u * zabs (a.signedSchur (succ H) b R l))) :=
  signed_live _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _)
    (a.signed_schur_difference H b u R l hp hl) live

theorem signed_schur_match (H b u R l y : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (cmp : Γ ⊢[PRAAx] matchesSignedJet a.p H (pw a.p u) (rowDenominator R a.words) y
      (a.signedSchur (succ H) b R l)) :
    let W := a.weights (succ H) u (clearRow R a.words)
    Γ ⊢[PRAAx] matchesJet a.p H (rowDenominator R a.words) (entry (a.schurSum (succ H) b W) l) y :=
  matches_of_difference _ _ _ _ _ _ _ hp (a.signed_schur_difference H b u R l hp hl) cmp

#print axioms signed_schur_difference
#print axioms signed_schur_live
#print axioms signed_schur_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
