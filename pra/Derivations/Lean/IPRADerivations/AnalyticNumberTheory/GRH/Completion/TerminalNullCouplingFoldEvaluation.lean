import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldValues

/-! Evaluation commutes with the whole product, using the same supplied list of lifted values in every prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockEvaluates (q F V z X m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    eval (Syn.shift q) (Syn.shift F) (entry (Syn.shift V) (var 0)) (Syn.shift z) ≐
      entry (Syn.shift X) (var 0))
ipra_subst blockEvaluates [Syn.subst_shift,Syn.shift_subst,subst_eval,subst_entry]

theorem block_evaluates_at (q F V z X m i : PTm n)
    (h : Γ ⊢[PRAAx] blockEvaluates q F V z X m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] eval q F (entry V i) z ≐ entry X i := by
  ipra_elim h at i with [hi] using [blockEvaluates,subst_eval,subst_entry]

theorem eval_block_expansion (p F S H A J V m z B X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] eval (pw p (succ H)) F A z ≐ B)
    (h : Γ ⊢[PRAAx] blockEvaluates (pw p (succ H)) F V z X m) :
    Γ ⊢[PRAAx] eval (pw p (succ H)) F (blockExpansion p F S H A J V m) z ≐
      poweredValues p F S H B J X m := by
  ipra_induct_upto m using [subst_eval,subst_blockExpansion,subst_poweredValues]
  · ipra_rw [block_expansion_zero,powered_values_zero] using [subst_eval]
    exact hA
  · ipra_step [ih,hi] with [hp,hF,h] using [Fermat.subst_prime,subst_blockEvaluates,
      subst_eval,subst_blockExpansion,subst_poweredValues]
    ipra_scope i sh Δ shifting [p,F,S,H,A,J,V,z,B,X]
    ipra_rw [block_expansion_succ] using [subst_eval]
    refine (eval_product p' F' S' H' _ _ z' hp hF).eqTrans
      (Prf.eqTrans ?_ (powered_values_succ p' F' S' H' B' J' X' i).eqSymm)
    refine HeckeColengthResidueAlgebra.product_congr _ _ _ ih ?_
    refine (eval_power p' F' S' H' (entry V' i) (pw p' (entry J' i)) z' hp hF).eqTrans ?_
    ipra_rw [block_evaluates_at _ _ _ _ _ _ _ h hi] using [subst_liftPower]

#print axioms block_evaluates_at
#print axioms eval_block_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
