import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowFactor

/-! # Trace of a row map after eliminating the reference coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat matMul_zero_left)
open RationalDivision (subtract subtract_congr rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_mul_cyclic matTrace_congr_matEq
  matSub subst_matSub matSub_at matTrace_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R h s i j k : PTm n}

/-- Reinserting the differences into the full space subtracts the row at each reference. -/
theorem reverse_factor (X : PTm n) (rep : Γ ⊢[PRAAx] representatives R h s) :
    Γ ⊢[PRAAx] matEq (matMul (pad (identityMat h) h s h) (coordinates R X h k) (h+s) h k)
      (matSub X (rows R X (h+s) k) (h+s) k) (h+s) k := by
  refine matEq_trans (matMul_vcat_left _ _ _ _ _ _ _)
    (matEq_trans (matEq_vcatMat (matMul_id_left _ _ _) (matMul_zero_left _ _ _ _)) ?_)
  change Γ ⊢[PRAAx] matEq (pad (coordinates R X h k) h s k) _ _ _
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [rep] using [subst_rationalEq,subst_cell,subst_pad,subst_coordinates,
    subst_matSub,subst_rows,subst_representatives]
  exact rationalEq_of_eq ((padded_at _ rep hi hj).eqTrans
    ((matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_congr (.eqRefl _) (rows_at _ _ hi hj))).eqSymm)

theorem induced_trace (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] valid F (h+s) (h+s)) :
    let H := selection F (h+s) (h+s)
    Γ ⊢[PRAAx] matTrace (induced F R h s) h ≐
      subtract (matTrace H (h+s)) (matTrace (rows R H (h+s) (h+s)) (h+s)) := by
  intro H
  exact (matTrace_congr_matEq (induced_factor rep ok)).eqSymm.eqTrans
    ((matTrace_mul_cyclic _ _ h (h+s)).eqTrans
      ((matTrace_congr_matEq (reverse_factor H rep)).eqTrans (matTrace_sub _ _ _)))

#print axioms reverse_factor
#print axioms induced_trace

end LeanProofs.IPRA.Analysis.RationalRowLookup
