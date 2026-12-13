import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerFactorDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPoint

/-! Removing one occurrence of a direction extracts its entry from the monomial. The input cells need no reduction hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_monomial_point (p F S H X a N v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hv : Γ ⊢[PRAAx] lt v N) :
    Γ ⊢[PRAAx] liftMonomial p F S H X a (pointPowers N v one) N ≐
      liftMul p F S H (cell X v a) (unit (liftPacket p F S H)) := by
  have d := point_degree (Γ := Γ) N v (pw p zero) hv
  have h := point_pure (Γ := Γ) N v (pw p zero) hv
  have eq := lift_monomial_pure p F S H X a _ N zero v hp d h
  ipra_rw [pw_zero] at eq using [subst_pointPowers,subst_liftMonomial,subst_liftPower]
  refine eq.eqTrans ((SlotEvaluation.power_next p F S H (cell X v a) zero).eqTrans ?_)
  refine Prf.eqTrans ?_ (lift_comm p F S H (unit (liftPacket p F S H)) (cell X v a) hp hF)
  exact product_congr _ _ _ (product_fold_zero (var 1) _ _ _ _ (cell X v a)) (.eqRefl _)

theorem lift_monomial_decrease (p F S H X a A B N v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hv : Γ ⊢[PRAAx] lt v N) (h : Γ ⊢[PRAAx] decreaseAt A B N v) :
    Γ ⊢[PRAAx] liftMul p F S H (cell X v a) (liftMonomial p F S H X a B N) ≐
      liftMonomial p F S H X a A N := by
  refine Prf.eqTrans ?_ (lift_monomial_add p F S H X a A (pointPowers N v one) B N hp hF ?_)
  · have u := lift_monomial_unit p F S H X a B N hp hF
    ipra_rw [lift_monomial_point p F S H X a N v hp hF hv] using [subst_liftMul]
    exact (product_congr _ _ _ (.eqRefl _) u.eqSymm).eqTrans
      (SlotEvaluation.assoc _ _ _ _ _ _ _ hp hF).eqSymm
  ipra_enter [ht] with [h] using [subst_decreaseAt,subst_entry,subst_pointPowers]
  exact (add_comm _ _).eqTrans ((congrAdd (.eqRefl _)
    ((point_powers_at _ _ _ _ ht).eqTrans (Common.mul_one_right _))).eqTrans
      (decrease_at _ _ _ _ _ h ht))

#print axioms lift_monomial_point
#print axioms lift_monomial_decrease

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
