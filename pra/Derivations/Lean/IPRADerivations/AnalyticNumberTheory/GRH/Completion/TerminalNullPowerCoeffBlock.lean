import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffMultiply
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstProduct

/-! Split a sparse product into blocks indexed by the final letter. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chunk (p F S H P Q v j l : PTm n) :=
  ap2 (sumF (offB (coordinateBody selector vectors))) (count P)
    (pairT (count P*v) (pairT (pairT (product p F S H P Q) j) l))
ipra_subst chunk [subst_product,subst_count]

theorem partial_block (p F S H P Q v j l : PTm n) :
    Γ ⊢[PRAAx] partialSum (product p F S H P Q) l (count P*succ v) j ≐
      partialSum (product p F S H P Q) l (count P*v) j + chunk p F S H P Q v j l := by
  unfold partialSum
  ipra_rw [mul_succ]
  exact sum_split _ _ _ _

theorem block_entry (p F S H P Q v j l w : PTm n) (hv : Γ ⊢[PRAAx] lt v (count Q))
    (hw : Γ ⊢[PRAAx] lt w (count P)) :
    Γ ⊢[PRAAx] inst2 (offB (coordinateBody selector vectors)) w
        (pairT (count P*v) (pairT (pairT (product p F S H P Q) j) l)) ≐
      eqb (exponent Q v + exponent P w) j * entry (liftMul p F S H (vector Q v) (vector P w)) l := by
  refine (inst2_offB_pair _ _ _ _).eqTrans ((coordinate_body_at _ _ _ _ _).eqTrans ?_)
  exact congrMul ((selector_at _ _ _).eqTrans
    (Common.congrEqb (product_exponent p F S H P Q w v hw hv) (.eqRefl _)))
    (entry_congr ((vector_at _ _ _).eqTrans (product_vector p F S H P Q w v hw hv)) (.eqRefl _))

theorem select_shift (a t j : PTm n) (ha : Γ ⊢[PRAAx] le a j) :
    Γ ⊢[PRAAx] eqb (a+t) j ≐ eqb t (monus j a) := by
  ipra_cases (eq_or_ne (a+t) j) as [e,ne] with [ha]
  · exact (eqb_of_eq e).eqTrans (eqb_of_eq
      ((add_monus' t a).eqSymm.eqTrans (congrMonus e (.eqRefl _)))).eqSymm
  · refine (eqb_of_ne ne).eqTrans (eqb_of_ne (.impI (ne.wk.impE ?_))).eqSymm
    exact (congrAdd (.eqRefl _) .hyp0).eqTrans (eq_add_of_le ha).eqSymm.wk

#print axioms partial_block
#print axioms block_entry
#print axioms select_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
