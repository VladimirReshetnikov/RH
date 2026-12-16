import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCentralShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSubtract

/-! # Equal split Gram matrices give a skew difference -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self matMul_sub_left
  matMul_sub_right transpose_matSub)
open RationalMetricGraph (sub_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G R S A J p b t : PTm n}

theorem skew_difference (eq : Γ ⊢[PRAAx] matEq (form G R A J p b t) (form G S A J p b t) t t) :
    Γ ⊢[PRAAx] RationalSkew.skew (RationalSkew.cross J (matSub R S p t) p t) t := by
  unfold form at eq
  have same := cancel_right eq
  have left := matEq_trans (RationalSkew.flip (Γ := Γ) J (matSub R S p t) p t)
    (matEq_trans (matMul_congr_left J t p t (transpose_matSub R S p t)) (matMul_sub_left _ _ J t p t))
  refine matEq_trans (matAdd_congr_matEq left (matMul_sub_right (transpose J p t) R S t p t))
    (matEq_trans (matEq_symm (sub_pair _ _ _ _ t t)) ?_)
  exact matEq_trans (matSub_congr_matEq same (matEq_refl _ t t)) (matSub_self _ t t)

#print axioms skew_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
