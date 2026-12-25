import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGeneratorTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovMatrix

/-! # One last column suffices for transport in a power basis

The earlier columns of the Krylov matrix satisfy the generator
identity by construction. At the last column the identity says
that the defining relation holds on the starting vector. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCyclicAction (power subst_power power_succ)
open RationalKrylovMatrix (krylov subst_krylov krylov_at krylov_succ)
open RationalMatrixAlgebra
open RationalMetricGraph (powerBasis subst_powerBasis generator_step)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a T X d i : PTm n}

def lastColumn (E T X d : PTm n) :=
  matEq (matMul (power T d d) X d d one)
    (matMul (krylov T X d) (matMul (entry E one) (stdCol d (pred d)) d d one) d d one) d one

ipra_subst lastColumn [subst_matEq,subst_matMul,subst_power,subst_krylov,subst_entry,subst_stdCol,
  PTm.subst_pred]

private theorem column_step (basis : Γ ⊢[PRAAx] powerBasis E d) (last : Γ ⊢[PRAAx] lastColumn E T X d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (matMul T (matMul (krylov T X d) (stdCol d i) d d one) d d one)
      (matMul (krylov T X d) (matMul (entry E one) (stdCol d i) d d one) d d one) d one := by
  ipra_rcases lt_or_le (succ i) d as low | endAt with [basis,last,hi]
  · exact matEq_trans (matEq_symm (krylov_succ T X low))
      (matMul_congr_right _ _ _ _ (matEq_symm (generator_step basis low)))
  · have full := le_antisymm hi endAt
    have pos := (congrPred full.eqSymm).eqTrans (pred_succ i)
    have next : _ ⊢[PRAAx] power T d d ≐ matMul T (power T d i) d d d :=
      (congrAp2 _ full.eqSymm (.eqRefl _)).eqTrans (power_succ T d i)
    unfold lastColumn at last
    ipra_rw [pos,next] at last using [subst_matEq,subst_matMul,subst_stdCol]
    exact matEq_trans (matMul_congr_right T d d one (krylov_at T X hi))
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) last)

theorem krylov_intertwine (basis : Γ ⊢[PRAAx] powerBasis E d)
    (last : Γ ⊢[PRAAx] lastColumn E T X d) :
    Γ ⊢[PRAAx] matEq (matMul T (krylov T X d) d d d)
      (matMul (krylov T X d) (entry E one) d d d) d d := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] with [basis,last] using [subst_powerBasis,subst_lastColumn,
    subst_matEq,subst_matMul,subst_stdCol,subst_krylov,subst_entry]
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (column_step basis last hi) (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

theorem field_of_lastColumn (src : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (basis : Γ ⊢[PRAAx] powerBasis E d) (hd : Γ ⊢[PRAAx] lt one d)
    (fld : Γ ⊢[PRAAx] isRatField F a d) (reg : Γ ⊢[PRAAx] inRegAlg F a d T)
    (pj : Γ ⊢[PRAAx] nonzero (determinant (krylov T X d) d))
    (last : Γ ⊢[PRAAx] lastColumn E T X d) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d :=
  field_of_generator src basis hd fld reg pj (krylov_intertwine basis last)

#print axioms subst_lastColumn
#print axioms krylov_intertwine
#print axioms field_of_lastColumn

end LeanProofs.IPRA.Analysis.RationalRegularTransport
