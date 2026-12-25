import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # No fixed vectors at intermediate powers in a field

A regular field operator of order N differs from the identity by an
invertible operator at each exponent strictly between zero and N. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isRatField_zero_or_nonzero_inRegAlg)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matEq_of_matSub_zero)
open RationalMatrixValuation (regular_power)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_id inRegAlg_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N E a U m j : PTm n}

theorem field_nonfixed (fld : Γ ⊢[PRAAx] isRatField E a m)
    (reg : Γ ⊢[PRAAx] inRegAlg E a m U)
    (ord : Γ ⊢[PRAAx] Fm.iff (matEq (power U m j) (identityMat m) m m) (dvd N j))
    (hj : Γ ⊢[PRAAx] le one j) (ltj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] nonzero (determinant (matSub (power U m j) (identityMat m) m m) m) := by
  have alg := fld.andE₁.andE₁
  have sub := inRegAlg_sub (regular_power j alg reg) (inRegAlg_id _ _ _ alg)
  have miss := Common.not_dvd_of_lt hj ltj
  ipra_rcases isRatField_zero_or_nonzero_inRegAlg fld sub as h | h with [ord,miss]
  · exact .botE _ (miss.impE (ord.iffMp (matEq_of_matSub_zero h)))
  exact h

#print axioms field_nonfixed

end LeanProofs.IPRA.Analysis.RationalCyclicAction
