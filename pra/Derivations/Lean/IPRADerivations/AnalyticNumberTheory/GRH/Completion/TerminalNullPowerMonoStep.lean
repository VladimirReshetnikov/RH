import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationPower

/-! Every sparse monomial step multiplies by the current power, including zero exponents and the first active factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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
open SlotEvaluation (unit_fold unit_square assoc)
open private choosePositive from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialMonomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_step (p F S H X a A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (unitAt : Γ ⊢[PRAAx] liftMul p F S H (unit (liftPacket p F S H))
      (liftMonomial p F S H X a A i) ≐ liftMonomial p F S H X a A i) :
    Γ ⊢[PRAAx] liftMonomial p F S H X a A (succ i) ≐
      liftMul p F S H (liftMonomial p F S H X a A i)
        (liftPower p F S H (cell X i a) (entry A i)) := by
  ipra_cases (eq_or_ne (entry A i) zero) as [z,nz] with [hp,hF,unitAt]
  · ipra_rw [lift_monomial_skip _ _ _ _ _ _ _ _ z,z] using [subst_liftMul,subst_liftPower]
    refine unitAt.eqSymm.eqTrans ((lift_comm _ _ _ _ _ _ hp hF).eqTrans ?_)
    exact product_congr _ _ _ (.eqRefl _) (product_fold_zero (var 1) _ _ _ _ _).eqSymm
  ipra_cases (eq_or_ne (totalDegree A i) zero) as [empty,active] with [hp,hF,nz]
  · ipra_rw [lift_monomial_take _ _ _ _ _ _ _ _ nz empty,lift_monomial_empty _ _ _ _ _ _ _ _ empty]
      using [subst_liftMul]
    exact (unit_fold (var 1) p F S H (entry A i) (cell X i a) hp hF).eqSymm
  exact (lift_monomial_next _ _ _ _ _ _ _ _).eqTrans
    ((choosePositive _ _ _ nz).eqTrans (choosePositive _ _ _ active))

theorem lift_monomial_unit (p F S H X a A N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H (unit (liftPacket p F S H))
      (liftMonomial p F S H X a A N) ≐ liftMonomial p F S H X a A N := by
  ipra_induct N using [subst_liftMonomial,subst_liftMul,subst_liftPacket,subst_unit]
  · ipra_rw [lift_monomial_start] using [subst_liftMul]
    exact unit_square _ _ _ _ hp hF
  · ipra_step [ih] with [hp,hF] using
      [subst_prime,subst_liftMonomial,subst_liftMul,subst_liftPacket,subst_unit]
    ipra_rw [factor_step _ _ _ _ _ _ _ _ hp hF ih] using [subst_liftMul]
    exact (assoc _ _ _ _ _ _ _ hp hF).eqSymm.eqTrans (product_congr _ _ _ ih (.eqRefl _))

theorem lift_monomial_factor (p F S H X a A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMonomial p F S H X a A (succ i) ≐
      liftMul p F S H (liftMonomial p F S H X a A i)
        (liftPower p F S H (cell X i a) (entry A i)) :=
  factor_step _ _ _ _ _ _ _ _ hp hF (lift_monomial_unit _ _ _ _ _ _ _ _ hp hF)

#print axioms lift_monomial_unit
#print axioms lift_monomial_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
