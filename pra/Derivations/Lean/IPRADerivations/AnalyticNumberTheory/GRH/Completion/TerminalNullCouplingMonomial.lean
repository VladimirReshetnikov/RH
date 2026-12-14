import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrefactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingFoldEvaluation

/-! Attach a single prefactor to a sparse expansion without changing the order or number of terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def attach (p F S H r B P : PTm n) := product p F S H (single r B) P
ipra_subst attach [subst_product,subst_single]

theorem count_attach (p F S H r B P : PTm n) :
    Γ ⊢[PRAAx] count (attach p F S H r B P) ≐ count P :=
  (product_count _ _ _ _ _ _).eqTrans
    ((congrMul (count_single _ _) (.eqRefl _)).eqTrans (one_mul _))

theorem attach_term (p F S H r B P t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (ht : Γ ⊢[PRAAx] lt t (count P)) :
    Γ ⊢[PRAAx] term (attach p F S H r B P) t ≐
      pairT (exponent P t + r) (liftMul p F S H B (vector P t)) := by
  have lo : Γ ⊢[PRAAx] lt zero (count (single r B)) :=
    le_congr (.eqRefl one) (count_single r B).eqSymm (le_refl one)
  have ix : Γ ⊢[PRAAx] count (single r B) * t + zero ≐ t :=
    (add_zero _).eqTrans ((congrMul (count_single r B) (.eqRefl t)).eqTrans (one_mul t))
  refine (entry_congr (.eqRefl _) ix.eqSymm).eqTrans
    ((product_term p F S H (single r B) P zero t lo ht).eqTrans ?_)
  refine Common.congrPairT (congrAdd (.eqRefl _) (single_exponent r B)) ?_
  exact (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) (single_vector r B)).eqTrans
    (lift_comm p F S H (vector P t) B hp hF)

theorem eval_attach (p F S H r B P z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] eval q F (attach p F S H r B P) z ≐
      liftMul p F S H (eval q F (single r B) z) (eval q F P z) :=
  eval_product p F S H (single r B) P z hp hF

#print axioms count_attach
#print axioms attach_term
#print axioms eval_attach

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
