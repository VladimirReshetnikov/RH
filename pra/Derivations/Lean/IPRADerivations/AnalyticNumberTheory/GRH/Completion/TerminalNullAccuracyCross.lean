import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionCoefficient
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorLoss
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreementSums
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianAgreementEmbedding

/-! A p-adic error in the jet yields the signed cross-product comparison even for a nonunit common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open RationalArithmetic (represents)
open RationalRepresentations (represents_add)

export RationalPrimeDivisibility
  (agreesAt subst_agreesAt absolute_multiple agree_self agree_congr agree_add agree_sum
   agree_integral_factor lose_denominator positive_order_integral divisible_times_weight
   weight_agreement denominatorOrders guardDigits guard_covers qAgrees subst_qAgrees
   qAgrees_QF q_agree_congr q_agree_self q_agree_symm q_agree_trans q_agree_add q_agree_mono
   q_divisible_embed q_integral_embed q_sub_embed q_agree_embed agrees_of_q_embed
   q_agree_negative q_agree_sub q_integral_mul q_agree_mul q_integral_sum q_agree_sum
   q_integral_product q_agree_product scalar_roundtrip scalar_roundtrip_of_eq agree_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_match_of_agreement (p H c D x y : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (rep : Γ ⊢[PRAAx] represents x (ZT.ofNat c*a) D)
    (h : Γ ⊢[PRAAx] agreesAt p (succ H) x y) :
    Γ ⊢[PRAAx] matchesSignedJet p H c D y a := by
  have r := represents_add _ _ _ _ _ _ rep (RationalArithmetic.negative_value y)
  refine dvd_congr (zabs_congr ?_) (absolute_multiple _ _ _ _ _ hp h r)
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg]
  ring

#print axioms signed_match_of_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
