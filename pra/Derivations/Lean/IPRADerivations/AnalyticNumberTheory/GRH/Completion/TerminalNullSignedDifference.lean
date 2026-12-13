import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedCoordinate

/-! The stored residue differs from the scaled signed coefficient by
an explicit integer multiple of the modulus. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedCorrection (q c : PTm n) (a : ZT n) : ZT n :=
  ⟨c*a.neg,quo (signedWeight q c a) q⟩

theorem signed_correction (q c z : PTm n) (a : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat z - ZT.ofNat c*a) (ZT.ofNat q * signedCorrection q c a) := by
  have split := natEq (eq_add_of_le hq)
  have div := natEq (div_mod_at (x := signedWeight q c a) (Common.pos_of_one_le hq)).andE₁
  have read := natEq hz
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ,signedCorrection,signedWeight,Q.mk_mul,Q.mk_add,Q.mk_one,map_mul,map_add,map_one]
    at split div read ⊢
  linear_combination read - div - Groth.ι (Q.mk Γ c)*Groth.ι (Q.mk Γ a.neg)*split

theorem signed_difference (q c z : PTm n) (a : ZT n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)) :=
  dvd_of_eq' (Common.pos_of_one_le hq)
    ((zabs_congr (ZT.toZ_eq (signed_correction q c z a hq hz))).eqTrans (zabs_scale _ _))

#print axioms signed_correction
#print axioms signed_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
