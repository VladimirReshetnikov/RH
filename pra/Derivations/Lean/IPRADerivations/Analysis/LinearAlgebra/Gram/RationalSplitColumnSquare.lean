import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnBalance

/-! # Expand the middle square and the two corrections at the isotropic end -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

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
  have a := matEq_trans (transpose_matMul D A p b t)
    (matEq_trans (matMul_congr_right (transpose A b t) t b p h)
      (matEq_symm (matMul_assoc _ G B t b b p)))
  have c := matEq_trans (transpose_matSub _ _ p t)
    (matSub_congr_matEq a (transpose_matMul C J p p t))
  exact matEq_trans (matMul_congr_left J t p t c)
    (matEq_trans (matMul_sub_left _ _ J t p t)
      (matSub_congr_matEq (matMul_assoc _ B J t b p t)
        (matEq_refl (metricGram (transpose C p p) J p t) t t)))

theorem adjust_right (A J C : PTm n)
    (h : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b) :
    Γ ⊢[PRAAx] matEq (matMul (transpose J p t) (adjust D C A J p b t) t p t)
      (matSub (cross G (matMul B J b p t) A b t) (metricGram C J p t) t t) t t := by
  let L := transpose J p t
  have a := matEq_trans (matMul_congr_right L t p b h)
    (matEq_trans (matEq_symm (matMul_assoc L _ G t p b b))
      (matMul_congr_left G t b b (matEq_symm (transpose_matMul B J b p t))))
  exact matEq_trans (matMul_sub_right L _ _ t p t)
    (matSub_congr_matEq
      (matEq_trans (matEq_symm (matMul_assoc L D A t p b t)) (matMul_congr_left A t b t a))
      (matEq_symm (matMul_assoc L C J t p p t)))

#print axioms square
#print axioms adjust_left
#print axioms adjust_right

end LeanProofs.IPRA.Analysis.RationalSplitColumn
