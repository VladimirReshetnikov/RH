import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMonomial

/-! Multiply two lifted monomials by adding their exponent vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_next (p F S H X i : PTm n) :
    Γ ⊢[PRAAx] liftPower p F S H X (succ i) ≐ liftMul p F S H (liftPower p F S H X i) X :=
  product_fold_succ (var 1) _ _ _ _ i X

theorem power_add (p F S H X i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftPower p F S H X (i+j) ≐ liftMul p F S H (liftPower p F S H X i) (liftPower p F S H X j) := by
  ipra_induct j using [subst_liftPower,subst_liftMul]
  · ipra_rw [add_zero] using [subst_liftPower]
    refine .eqTrans ?_ (product_congr _ _ _ (.eqRefl _) (product_fold_zero (var 1) _ _ _ _ X).eqSymm)
    exact (unit_fold (var 1) p F S H i X hp hF).eqSymm.eqTrans (lift_comm _ _ _ _ _ _ hp hF)
  · ipra_step [ih] with [hp,hF] using [subst_prime,subst_liftPower,subst_liftMul]
    ipra_rw [add_succ,power_next,power_next] using [subst_liftPower,subst_liftMul]
    exact (product_congr _ _ _ ih (.eqRefl _)).eqTrans (assoc _ _ _ _ _ _ _ hp hF)

theorem paired (p F S H X A B C N : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift C) (var 0) ≐ entry (Syn.shift A) (var 0) + entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] monomial p F S H X C N ≐
      liftMul p F S H (monomial p F S H X A N) (monomial p F S H X B N) := by
  ipra_induct_upto N using [subst_monomial,subst_liftMul]
  · ipra_rw [monomial_zero,monomial_zero,monomial_zero] using [subst_liftMul]
    exact (unit_square _ _ _ _ hp hF).eqSymm
  · ipra_step [ih,hi] with [hp,hF] using [subst_prime,subst_monomial,subst_liftMul]
    have eq := h.allOpen.wk.wk.impE hi
    ipra_rw [monomial_succ,monomial_succ,monomial_succ,ih,eq,power_add _ _ _ _ _ _ _ hp hF]
      using [subst_liftMul,subst_liftPower]
    exact shuffle _ _ _ _ _ _ _ _ hp hF

#print axioms power_next
#print axioms power_add
#print axioms paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
