import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnivariateDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.Algebra.FiniteSeries.TwistQuotient

/-! # The integral twist is a divisibility test on a computed quotient

The condition on the character is unchanged. For each coefficient
of the quotient at index j, divide every coordinate by p^j. This
computes a witness whenever one exists at the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralTwist (p k F R S d e z g Y : PTm n) :=
  primitiveResidue p k F R S z (pred (pw p e)) ⋏
    indexDivisible p F (succ d) (twistQuotient p k F R S d z g Y)
ipra_subst integralTwist [pw,subst_primitiveResidue,subst_indexDivisible,subst_twistQuotient]

def twistWitness (p k F R S d z g Y : PTm n) :=
  indexQuotient p F (succ d) (twistQuotient p k F R S d z g Y)
ipra_subst twistWitness [subst_indexQuotient,subst_twistQuotient]

theorem univariate_of_integral_twist (p k F R S d e z g Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (fixed : Γ ⊢[PRAAx] jetMul (pw p k) F R S (succ d) Y (jetUnit (pw p k) F R S (succ d)) ≐ Y)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (test : Γ ⊢[PRAAx] integralTwist p k F R S d e z g Y) :
    Γ ⊢[PRAAx] univariateTwist p k F R S d e z g (twistWitness p k F R S d z g Y) Y := by
  have pos := le_trans Common.one_le_two hq
  have norm := twist_quotient_normalized p k F R S d z g Y pos
  have recover := jet_dilation_quotient _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁) norm test.andE₂
  exact .andI test.andE₁ ((twist_quotient_mul p k F R S d z g Y hq hF hR fixed init).eqSymm.eqTrans
    (jet_mul_congr _ _ _ _ _ (.eqRefl _) recover.eqSymm))

theorem integral_twist_of_univariate (p k F R S d e z g W Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hk : Γ ⊢[PRAAx] le d k)
    (init : Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit (pw p k) F R S)
    (rel : Γ ⊢[PRAAx] univariateTwist p k F R S d e z g W Y) :
    Γ ⊢[PRAAx] integralTwist p k F R S d e z g Y := by
  let q := pw p k
  have norm := jet_dilation_normalized q F (succ d) p W (le_trans Common.one_le_two hq)
  have fixed := (monic_jet_mul_unit_as_scale_one q F R S (succ d) _ hq hF hR).eqTrans norm
  have eq := twist_quotient_of_relation _ _ _ _ _ _ _ _ _ _ _ hq hF hR init fixed rel
  refine .andI rel.andE₁ ?_
  ipra_rw [eq] using [subst_indexDivisible]
  exact index_divisible_dilation _ _ _ _ _ hp hk

#print axioms univariate_of_integral_twist
#print axioms integral_twist_of_univariate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
