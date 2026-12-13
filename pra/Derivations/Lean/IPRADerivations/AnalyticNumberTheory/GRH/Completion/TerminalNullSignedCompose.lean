import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedLift

/-! Replace the integer sum by any congruent signed sum before
applying the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compose_signed_difference (q c z : PTm n) (a b : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (left : Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (right : Γ ⊢[PRAAx] dvd q (zabs (a-b))) :
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*b)) := by
  have e : ZT.toZ Γ ((ZT.ofNat z - ZT.ofNat c*a) + ZT.ofNat c*(a-b)) =
      ZT.toZ Γ (ZT.ofNat z - ZT.ofNat c*b) := by
    simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul]
    ring
  exact dvd_congr (zabs_congr e) (dvd_zabs_add (Common.pos_of_one_le hq) left
    (signed_dvd_mul _ _ _ hq right))

#print axioms compose_signed_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
