import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadExpansion

/-! An ordinary evaluation of a lifted product is multiplicative modulo the full precision when the degrees fit. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_shift (p F S H A d j z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (lo : Γ ⊢[PRAAx] low F A d)
    (room : Γ ⊢[PRAAx] lt (d+j) F) :
    Γ ⊢[PRAAx] rem (value F (liftMul p F S H A (coordinateVector F j)) z) (pw p (succ H)) ≐
      rem (value F A z * pw z j) (pw p (succ H)) := by
  have hF := le_trans (Common.one_le_succ _) room
  have hj := lt_of_le_of_lt (le_add_left _ _) room
  ipra_rw [lift_comm p F S H A _ hp hF] using [subst_value]
  refine (value_step _ _ _ _ _ _ _ _ hp hF lo ?_).eqTrans ?_
  · ipra_enter [_hi,leq] with [hp,room,hj] using [subst_prime,subst_value,subst_liftMul,subst_coordinateVector]
    ipra_scope i sh Δ shifting [p,F,S,H,d,j,z]
    have small := le_congr (add_comm i j') (.eqRefl _) (add_le_add_right j' leq)
    have fit := lt_of_le_of_lt small room
    have e := lift_mul_monomial p' F' S' H' j' i hp fit
    ipra_rw [e,value_basis _ _ _ fit,value_basis _ _ _ hj,pw_add] using [subst_value]
  · exact congrAp2 remF ((congrMul (value_basis _ _ _ hj) (.eqRefl _)).eqTrans (mul_comm _ _)) (.eqRefl _)

theorem value_mul (p F S H A B d e z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] low F A d) (hb : Γ ⊢[PRAAx] low F B e)
    (room : Γ ⊢[PRAAx] lt (d+e) F) :
    Γ ⊢[PRAAx] rem (value F (liftMul p F S H A B) z) (pw p (succ H)) ≐
      rem (value F A z * value F B z) (pw p (succ H)) := by
  refine value_step _ _ _ _ _ _ _ _ hp (le_trans (Common.one_le_succ _) room) hb ?_
  ipra_enter [_hi,hi] with [hp,ha,room] using [subst_prime,subst_low,subst_value,subst_liftMul]
  exact value_shift _ _ _ _ _ _ _ _ hp ha (lt_of_le_of_lt (add_le_add_left _ hi) room)

#print axioms value_shift
#print axioms value_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
