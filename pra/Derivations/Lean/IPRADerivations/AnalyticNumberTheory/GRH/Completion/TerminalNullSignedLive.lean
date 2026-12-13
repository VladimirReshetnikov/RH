import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedMatch

/-! Reduce the explicit signed difference by one digit. If the
observed coordinate survives this reduction, so does the scaled
signed integer. -/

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem extra_signed_difference (p H c z : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : let q := pw p (succ (succ H))
      Γ ⊢[PRAAx] z ≐ rem (signedWeight q c a) q) :
    Γ ⊢[PRAAx] dvd (pw p (succ H)) (zabs (ZT.ofNat z - ZT.ofNat c*a)) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have lo := Common.pos_of_one_le (pw_one_le pos (succ H))
  have hi := pw_one_le pos (succ (succ H))
  exact dvd_trans' lo (Common.pos_of_one_le hi) (dvd_of_eq' lo (pw_succ p (succ H)))
    (signed_difference _ _ _ _ hi h)

theorem signed_live (q c z : PTm n) (a : ZT n)
    (hq : Γ ⊢[PRAAx] le one q)
    (diff : Γ ⊢[PRAAx] dvd q (zabs (ZT.ofNat z - ZT.ofNat c*a)))
    (live : Γ ⊢[PRAAx] neg (rem z q ≐ zero)) :
    Γ ⊢[PRAAx] neg (dvd q (c*zabs a)) := by
  refine .impI (live.wk.impE ?_)
  have e := dvd_zabs_add (Common.pos_of_one_le hq).wk diff.wk
    (dvd_congr (zabs_scale c a).eqSymm Prf.hyp0)
  have cancel : ZT.toZ (dvd q (c*zabs a) :: Γ) (ZT.ofNat z - ZT.ofNat c*a + ZT.ofNat c*a) =
      ZT.toZ (dvd q (c*zabs a) :: Γ) (ZT.ofNat z) := by
    rw [ZT.toZ_add,ZT.toZ_sub,sub_add_cancel]
  exact dvd_congr ((zabs_congr cancel).eqTrans (zabs_ofNat z)) e

#print axioms extra_signed_difference
#print axioms signed_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
