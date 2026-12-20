import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnBalance

/-! # Expand the middle square and the two corrections at the isotropic end -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
  (matSub subst_matSub matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matSub metricGram
   subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}

def cross (G A V b t : PTm n) :=
  matMul (matMul (transpose A b t) G t b b) V t b t

theorem square (G A V b t : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matSub A V b t) b t)
      (matSub (matSub (metricGram G A b t) (cross G A V b t) t t)
        (matSub (cross G V A b t) (metricGram G V b t) t t) t t) t t := by
  have e := matEq_trans (matMul_congr_left G t b b (transpose_matSub (Γ := Γ) A V b t))
    (matMul_sub_left _ _ G t b b)
  exact matEq_trans (matMul_congr_left (matSub A V b t) t b t e)
    (matEq_trans (matMul_sub_left _ _ _ t b t)
      (matSub_congr_matEq (matMul_sub_right _ A V t b t) (matMul_sub_right _ A V t b t)))

def adjust (D C A J p b t : PTm n) :=
  matSub (matMul D A p b t) (matMul C J p p t) p t

theorem adjust_left (A J C : PTm n)
    (h : Γ ⊢[PRAAx] matEq (transpose D p b) (matMul G B b b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (adjust D C A J p b t) p t) J t p t)
      (matSub (cross G A (matMul B J b p t) b t) (metricGram (transpose C p p) J p t) t t) t t := by
  unfold adjust cross metricGram
  ipra_mat_expr [h]

theorem adjust_right (A J C : PTm n)
    (h : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b) :
    Γ ⊢[PRAAx] matEq (matMul (transpose J p t) (adjust D C A J p b t) t p t)
      (matSub (cross G (matMul B J b p t) A b t) (metricGram C J p t) t t) t t := by
  unfold adjust cross metricGram
  ipra_mat_expr [h]

#print axioms square
#print axioms adjust_left
#print axioms adjust_right

end LeanProofs.IPRA.Analysis.RationalSplitColumn
