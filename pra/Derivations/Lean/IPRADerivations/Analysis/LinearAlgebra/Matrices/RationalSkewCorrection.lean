import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewSolution
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSubtract

/-! # Skew-symmetry of the alternating correction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSkew

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_comm matAdd_zero_right)
open RationalLocalOptimalCarry (transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matSub transpose_matAdd matSub_congr_matEq matSub_self)
open RationalMetricGraph (add_pair sub_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C p : PTm n}

theorem adjust_skew (B : PTm n) (h : Γ ⊢[PRAAx] skew C p) :
    Γ ⊢[PRAAx] skew (adjust B C p) p := by
  let T := transpose B p p
  let D := matAdd T C p p
  have flip := matEq_trans (transpose_matAdd (Γ := Γ) T C p p)
    (matAdd_congr_matEq (transpose_transpose B p p) (matEq_refl _ p p))
  have sum := matEq_trans (matAdd_congr_matEq flip (matEq_refl D p p))
    (matEq_trans (add_pair B _ T C p p)
      (matEq_trans (matAdd_congr_matEq (matAdd_comm B T p p) h) (matAdd_zero_right _ p p)))
  refine matEq_trans (matAdd_congr_matEq (transpose_matSub B D p p) (matEq_refl _ p p))
    (matEq_trans (matEq_symm (sub_pair T B _ D p p)) ?_)
  exact matEq_trans (matSub_congr_matEq (matEq_refl _ p p) sum) (matSub_self _ p p)

#print axioms adjust_skew

end LeanProofs.IPRA.Analysis.RationalSkew
