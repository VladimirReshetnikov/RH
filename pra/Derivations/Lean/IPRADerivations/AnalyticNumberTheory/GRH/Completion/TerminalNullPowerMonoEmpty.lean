import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialSelect

/-! The sparse monomial program returns the unit whenever every exponent in its prefix is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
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
open private monoData monoBase monoNext from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialMonomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_monomial_start (p F S H X a A : PTm n) :
    Γ ⊢[PRAAx] liftMonomial p F S H X a A zero ≐ unit (liftPacket p F S H) := by
  refine (rec2_zero monoBase monoNext (monoData p F S H X a A)).eqTrans ?_
  ipra_eval [monoBase,monoData,subst_unit,subst_liftPacket]

theorem lift_monomial_empty (p F S H X a A N : PTm n)
    (h : Γ ⊢[PRAAx] totalDegree A N ≐ zero) :
    Γ ⊢[PRAAx] liftMonomial p F S H X a A N ≐ unit (liftPacket p F S H) := by
  ipra_induct_upto N using [subst_liftMonomial,subst_unit,subst_liftPacket]
  · exact lift_monomial_start _ _ _ _ _ _ _
  · ipra_step [ih,hi] with [h] using [subst_liftMonomial,subst_unit,subst_liftPacket,totalDegree]
    have z := le_antisymm (le_congr (.eqRefl _) h (coordinate_bound _ _ _ hi)) (zero_le _)
    exact (lift_monomial_skip _ _ _ _ _ _ _ _ z).eqTrans ih

#print axioms lift_monomial_start
#print axioms lift_monomial_empty

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
