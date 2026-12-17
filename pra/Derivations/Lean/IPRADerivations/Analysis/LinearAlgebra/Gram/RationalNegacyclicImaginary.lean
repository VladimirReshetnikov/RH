import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealScalar

/-! # The middle power is an imaginary unit in even dimension -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalCoupled (imaginary)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol regRep_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r h : PTm n}

theorem middle_unit (hr : Γ ⊢[PRAAx] le one r) (dim : Γ ⊢[PRAAx] h ≐ r+r) :
    Γ ⊢[PRAAx] imaginary (basis h) (stdCol h zero) (conjugation h) h (stdCol h r) := by
  have low : Γ ⊢[PRAAx] lt r h := by ipra_le! with [hr,dim]
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [low]
  refine .andI ?_ ?_
  · have act := matEq_trans (regRep_stdCol (basis h) h r low) (matEq_of_eq (basis_at low))
    refine matEq_trans (matMul_congr_left _ _ _ _ act) (matEq_trans (shift_basis r low) ?_)
    have turn := dim.eqSymm.eqTrans (zero_add h).eqSymm
    ipra_rw [turn] using [subst_matEq,subst_power]
    exact matEq_trans (wrap zero hh) (matNeg_congr_matEq (matEq_of_eq (below (j := zero) hh)))
  · refine matEq_trans (conjugate_action low) (matNeg_congr_matEq (matEq_of_eq ?_))
    ipra_rw [Common.monus_of_eq dim] using [subst_power]
    exact below low

theorem binary_unit (e : PTm n) :
    let h := pw two (succ e)
    Γ ⊢[PRAAx] imaginary (basis h) (stdCol h zero) (conjugation h) h (stdCol h (pw two e)) := by
  intro h
  exact middle_unit (pw_one_le Common.one_le_two e) ((pw_succ two e).eqTrans (by ipra_ring))

#print axioms middle_unit
#print axioms binary_unit

end LeanProofs.IPRA.Analysis.RationalNegacyclic
