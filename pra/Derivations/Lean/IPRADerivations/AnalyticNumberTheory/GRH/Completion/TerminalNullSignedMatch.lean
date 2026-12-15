import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NumeratorPairing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCoordinate

/-! Move a cleared cross product comparison from a signed integer sum
to its detected natural coordinate. No cancellation of the clearing factor
or the denominator of the comparison is needed for this step. -/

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
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)

export RationalNumeratorPairing (liftedRow liftedCoordinate lifted_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesSignedJet (p H c W y : PTm n) (a : ZT n) :=
  dvd (pw p (succ H)) (zabs (ZT.ofNat (denominatorOf y)*(ZT.ofNat c*a) - numeratorOf y*ZT.ofNat W))

theorem matches_of_difference (p H c W z y : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] dvd (pw p (succ H)) (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (cmp : Γ ⊢[PRAAx] matchesSignedJet p H c W y a) :
    Γ ⊢[PRAAx] matchesJet p H W z y := by
  let b := ZT.ofNat c*a
  let D := denominatorOf y
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  have pos := Common.pos_of_one_le hq
  have e : ZT.toZ Γ (ZT.ofNat D*(ZT.ofNat z - b) + (ZT.ofNat D*b - numeratorOf y*ZT.ofNat W)) =
      ZT.toZ Γ (ZT.ofNat (D*z) - numeratorOf y*ZT.ofNat W) := by
    simp only [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,map_mul]
    ring
  have defect := dvd_congr (zabs_scale D _).eqSymm
    (dvd_congr (mul_comm _ D) (dvd_mul' pos D diff))
  exact dvd_congr (zabs_congr e) (dvd_zabs_add pos defect cmp)

theorem matches_of_signed (p H c W z y : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] z ≐ rem (signedWeight (pw p (succ H)) c a) (pw p (succ H)))
    (cmp : Γ ⊢[PRAAx] matchesSignedJet p H c W y a) :
    Γ ⊢[PRAAx] matchesJet p H W z y :=
  matches_of_difference p H c W z y a hp
    (signed_difference _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) hz) cmp

#print axioms matches_of_difference
#print axioms matches_of_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
