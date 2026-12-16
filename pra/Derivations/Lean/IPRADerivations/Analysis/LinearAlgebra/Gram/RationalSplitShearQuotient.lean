import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitShearProduct

/-! # Right quotient of two split shears

The difference of the two lower parameters determines the cross term
to subtract from the difference of the corner parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd_assoc matAdd_comm matAdd_congr_matEq matEq_hcatMat
  matEq_vcatMat matNeg_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shear_congr {D C B E K A p b : PTm n} (d : Γ ⊢[PRAAx] matEq D E p b)
    (c : Γ ⊢[PRAAx] matEq C K p p) (a : Γ ⊢[PRAAx] matEq B A b p) :
    Γ ⊢[PRAAx] matEq (shear D C B p b) (shear E K A p b) (p+(b+p)) (p+(b+p)) :=
  matEq_vcatMat (matEq_hcatMat (matEq_refl _ p p) (matEq_hcatMat d (matNeg_congr_matEq c)))
    (matEq_hcatMat (matEq_refl _ (b+p) p)
      (matEq_vcatMat (matEq_hcatMat (matEq_refl _ b b) (matNeg_congr_matEq a))
        (matEq_refl _ p (b+p))))

theorem shear_quotient (D C B E K A p b : PTm n) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b)
      (shear (matSub E D p b) (matSub (matSub K C p p) (matMul D (matSub A B b p) p b p) p p)
        (matSub A B b p) p b) q q q) (shear E K A p b) q q := by
  let Z := matMul D (matSub A B b p) p b p
  have restore (X Y m r : PTm n) := matEq_trans (matAdd_comm (Γ := Γ) X (matSub Y X m r) m r)
    (matAdd_sub_cancel Y X m r)
  refine matEq_trans (shear_product D C B _ _ _ p b)
    (shear_congr (restore D E p b) ?_ (restore B A b p))
  exact matEq_trans (matAdd_assoc C _ Z p p)
    (matEq_trans (matAdd_congr_matEq (matEq_refl C p p) (matAdd_sub_cancel _ Z p p)) (restore C K p p))

#print axioms shear_quotient

end LeanProofs.IPRA.Analysis.RationalSplitColumn
