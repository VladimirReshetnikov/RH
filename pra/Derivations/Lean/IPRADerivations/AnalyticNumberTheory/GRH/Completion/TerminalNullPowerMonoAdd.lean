import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoStep

/-! Pointwise addition of exponent vectors gives multiplication in the lifted residue algebra. -/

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
open SlotEvaluation (unit_square shuffle power_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_monomial_add (p F S H X a A B C N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift B) (var 0) + entry (Syn.shift C) (var 0) ≐ entry (Syn.shift A) (var 0))) :
    Γ ⊢[PRAAx] liftMul p F S H (liftMonomial p F S H X a B N) (liftMonomial p F S H X a C N) ≐
      liftMonomial p F S H X a A N := by
  ipra_induct_upto N using [subst_liftMul,subst_liftMonomial]
  · ipra_rw [lift_monomial_start,lift_monomial_start,lift_monomial_start] using [subst_liftMul]
    exact unit_square _ _ _ _ hp hF
  · ipra_step [ih,hi] with [hp,hF] using [subst_prime,subst_liftMul,subst_liftMonomial]
    have eq := h.allOpen.wk.wk.impE hi
    ipra_scope i sh Δ shifting [p,F,S,H,X,a,A,B,C]
    ipra_rw [lift_monomial_factor p' F' S' H' X' a' B' i hp hF,
      lift_monomial_factor p' F' S' H' X' a' C' i hp hF,
      lift_monomial_factor p' F' S' H' X' a' A' i hp hF,eq.eqSymm] using [subst_liftMul,subst_liftPower]
    exact (shuffle _ _ _ _ _ _ _ _ hp hF).eqTrans
      (product_congr _ _ _ ih (power_add _ _ _ _ _ _ _ hp hF).eqSymm)

#print axioms lift_monomial_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
