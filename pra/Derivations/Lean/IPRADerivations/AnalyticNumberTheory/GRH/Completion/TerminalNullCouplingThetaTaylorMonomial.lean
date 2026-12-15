import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.EvenMonomialRead
import IPRADerivations.Algebra.FiniteSeries.MonomialScale

/-! # The j-th term in the cleared exponential with a signed quadratic parameter -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticInput (p k F R S d h : PTm n) :=
  let q := pw p k
  let V := actionScalar q F R S (signedResidue p k h)
  jetMainData p k F R S (coeffUnit q F R S) zero (succ d) (jetMonomial q F (succ d) two V)
ipra_subst quadraticInput [pw,subst_actionScalar,subst_signedResidue,subst_jetMainData,
  subst_coeffUnit,subst_jetMonomial]

theorem quadratic_input_at (p k F R S d h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    Γ ⊢[PRAAx] inst2 orderExpBody j (quadraticInput p k F R S d h) ≐
      jetMonomial q F (succ d) (j+j)
        (actionScalar q F R S (signedWeight p k j (FiniteExponential.powerCode h j))) := by
  intro q
  let V := actionScalar q F R S (signedResidue p k h)
  refine (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_scaled_monomial_power q F R S (succ d) (weight p k (j+j) j) two V j
    ((p+one)*j) hq hF hR).eqTrans ?_
  exact jet_monomial_congr _ _ _ (double_index j) (signed_weight_power _ _ _ _ _ _ _ hp hq hF hR)

#print axioms quadratic_input_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
