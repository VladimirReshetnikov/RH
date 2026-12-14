import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualTermOffset

/-! Group the terms of a sparse product by the term of its right factor. Each group attaches one monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (coordinateBody)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem outer_offset (p F S H P Q i t j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (count P)) (ht : Γ ⊢[PRAAx] lt t (count Q)) :
    Γ ⊢[PRAAx] inst2 (offB (coordinateBody selector vectors)) t
      (pairT (count Q*i) (pairT (pairT (product p F S H Q P) j) l)) ≐
      inst2 (coordinateBody selector vectors) t
        (pairT (pairT (attach p F S H (exponent P i) (vector P i) Q) j) l) := by
  have h := attach_term p F S H (exponent P i) (vector P i) Q t hp hF ht
  have e := (product_exponent p F S H Q P t i ht hi).eqTrans
    ((add_comm _ _).eqTrans h.fstE.eqSymm)
  have v := (product_vector p F S H Q P t i ht hi).eqTrans h.sndE.eqSymm
  refine (inst2_offB_pair _ _ _ _).eqTrans ((LiftDual.selector_coordinate _ _ _ _).eqTrans ?_)
  exact (congrMul (Common.congrEqb e (.eqRefl _)) (entry_congr v (.eqRefl _))).eqTrans
    (LiftDual.selector_coordinate _ _ _ _).eqSymm

#print axioms outer_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
