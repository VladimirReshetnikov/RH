import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionCoefficient

/-! A p-adic error in the jet yields the signed cross-product comparison even for a nonunit common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open Valuation (pw_pos')
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open RationalSupMetric (denominatorOf numeratorOf)
open RationalArithmetic (add negative multiply represents subst_add subst_negative subst_multiply)
open RationalRepresentations (represents_self represents_add represents_multiply represents_negative)
open RationalAlgebra (add_congr negative_congr multiply_congr add_shuffle negative_add multiply_add
  multiply_negative multiply_associative multiply_commutative)
open RationalNormalForm (denominator_positive absolute_scale_right)
open SpreadCodedPAdicIntegrality (sDivisible subst_sDivisible sDivisible_add sDivisible_congr
  sDivisible_of_represents sDivisible_normalize sDivisible_multiply sDivisible_zero_exp
  sDivisible_congr_exp)
open private dvd_pw_cancel_of_not_dvd from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agreesAt (p k x y : PTm n) := sDivisible p k (add x (negative y))
ipra_subst agreesAt

theorem absolute_multiple (p k z D : PTm n) (u : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] sDivisible p k z) (rep : Γ ⊢[PRAAx] represents z u D) :
    Γ ⊢[PRAAx] dvd (pw p k) (zabs u) := by
  have eq := ((absolute_scale_right u (denominatorOf z) (Γ := Γ)).eqSymm.eqTrans
    (zabs_congr (ZT.toZ_eq rep))).eqTrans (absolute_scale_right (numeratorOf z) D)
  apply dvd_pw_cancel_of_not_dvd hp (Common.pos_of_one_le (denominator_positive z)) h.andE₁
  exact dvd_congr (eq.eqSymm.eqTrans (mul_comm _ _))
    (dvd_mul' (pw_pos' (Common.pos_of_two_le hp.andE₁) _) D h.andE₂)

theorem signed_match_of_agreement (p H c D x y : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (rep : Γ ⊢[PRAAx] represents x (ZT.ofNat c*a) D)
    (h : Γ ⊢[PRAAx] agreesAt p (succ H) x y) :
    Γ ⊢[PRAAx] matchesSignedJet p H c D y a := by
  have r := represents_add _ _ _ _ _ _ rep (RationalArithmetic.negative_value y)
  refine dvd_congr (zabs_congr ?_) (absolute_multiple _ _ _ _ _ hp h r)
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_neg]
  ring

#print axioms absolute_multiple
#print axioms signed_match_of_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
