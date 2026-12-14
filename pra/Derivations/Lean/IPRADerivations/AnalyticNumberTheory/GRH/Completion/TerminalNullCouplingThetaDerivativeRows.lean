import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDerivativeConvolution
import IPRADerivations.Algebra.DividedPowers.FactorialAgreement

/-! # Clear the computed derivatives by the degree of the monomial

A row at index i is multiplied by the integral weight p^i / i!.
This program uses the curve parameters directly. Its agreement with
ordinary Taylor data, when available, is a separate statement. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeBody : PTm 2 :=
  let pk := fstT (fstT (var 1))
  let p := fstT pk
  let k := sndT pk
  let i := var 0
  scaledRow (pw p k) (sndT (fstT (var 1))) (weight p k (i+i) i) (sndT (var 1)) i

def derivativeRows (p k F N H : PTm n) :=
  sequence derivativeBody (succ N) (pairT (pairT (pairT p k) F) H)
ipra_subst derivativeRows [subst_sequence]

def clearedCurve (p k F R S a b N : PTm n) :=
  derivativeRows p k F N (curveHistory (pw p k) F R S a b N)
ipra_subst clearedCurve [subst_derivativeRows,subst_curveHistory,pw]

theorem derivative_row_at (p k F N H i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (derivativeRows p k F N H) i ≐
      scaledRow (pw p k) F (weight p k (i+i) i) H i := by
  refine (sequence_decode derivativeBody (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [derivativeBody,subst_scaledRow,subst_weight,pw]

theorem cleared_curve_agreement {p k F R S a b H N i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations (pw p k) F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (clearedCurve p k F R S a b N) i ≐ scaledRow (pw p k) F (pw p i) H i := by
  have row := factorial_agreement hq hF hR hb ht hi
  refine (derivative_row_at _ _ _ _ _ _ hi).eqTrans ?_
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact (scalar_right_congr _ _ _ (readX_row row)).eqTrans (factorial_weight_scale _ _ _ _ _ hp)
  · exact (scalar_right_congr _ _ _ (readY_row row)).eqTrans (factorial_weight_scale _ _ _ _ _ hp)
  · exact (scalar_right_congr _ _ _ (readV_row row)).eqTrans (factorial_weight_scale _ _ _ _ _ hp)
  · exact (scalar_right_congr _ _ _ (readT_row row)).eqTrans (factorial_weight_scale _ _ _ _ _ hp)

#print axioms derivative_row_at
#print axioms cleared_curve_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
