import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Transfer scalar congruences to packed vectors without a bound on their entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_residue_congr (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] scalarVector q F a A ≐ scalarVector q F b A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,e] using [subst_scalarVector]
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact rem_mul_congr (Common.pos_of_one_le hq) e (.eqRefl _)

theorem scalar_product_congr (q F a b c d A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem (a*b) q ≐ rem (c*d) q) :
    Γ ⊢[PRAAx] scalarVector q F a (scalarVector q F b A) ≐
      scalarVector q F c (scalarVector q F d A) :=
  (scalar_vector_multiply _ _ _ _ _ hq).eqTrans
    ((scalar_residue_congr _ _ _ _ _ hq e).eqTrans (scalar_vector_multiply _ _ _ _ _ hq).eqSymm)

#print axioms scalar_residue_congr
#print axioms scalar_product_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
