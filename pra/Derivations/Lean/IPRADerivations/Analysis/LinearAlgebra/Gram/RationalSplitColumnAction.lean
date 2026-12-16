import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnShear

/-! # Shear action on the three blocks of a column family -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockMatrices (vcatMat subMat subst_subMat)
open RationalBlockTriangular (blockUpperTri matAdd matEq_vcatMat matMul_vcat_left
  matMul_hcat_vcat matAdd_congr_matEq matMul_zero_left matAdd_zero_left)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open private subMat_subMat from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem upper_action (D B X Y p q t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockUpperTri (identityMat p) D B p q)
        (vcatMat X Y p q t) (p+q) (p+q) t)
      (vcatMat (matAdd X (matMul D Y p q t) p t) (matMul B Y q q t) p q t) (p+q) t := by
  refine matEq_trans (matMul_vcat_left _ _ _ p q (p+q) t) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_vcat _ D X Y p p q t)
      (matAdd_congr_matEq (matMul_id_left X p t) (matEq_refl _ p t))
  exact matEq_trans (matMul_hcat_vcat _ B X Y q p q t)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left q p t X) (matEq_refl _ q t))
      (matAdd_zero_left _ q t))

theorem action (D C B R A J p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (shear D C B p b) (stack R A J p b t) (p+(b+p)) (p+(b+p)) t)
      (stack (matAdd R (matSub (matMul D A p b t) (matMul C J p p t) p t) p t)
        (matSub A (matMul B J b p t) b t) J p b t) (p+(b+p)) t := by
  refine matEq_trans (upper_action _ _ R _ p (b+p) t) (matEq_vcatMat ?_ ?_)
  · exact matAdd_congr_matEq (matEq_refl R p t) (matEq_trans (matMul_hcat_vcat D _ A J p b p t)
      (matAdd_congr_matEq (matEq_refl _ p t) (matMul_neg_left C J p p t)))
  exact matEq_trans (upper_action _ _ A J b p t)
    (matEq_vcatMat (matAdd_congr_matEq (matEq_refl A b t) (matMul_neg_left B J b p t))
      (matMul_id_left J p t))

theorem stack_rows (Y p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (stack (subMat Y zero zero p t) (subMat Y p zero b t)
      (subMat Y (p+b) zero p t) p b t) Y (p+(b+p)) t := by
  have r : Γ ⊢[PRAAx] le (zero+b) (b+p) := le_congr (zero_add b).eqSymm (.eqRefl _) (le_add_right b p)
  have c : Γ ⊢[PRAAx] le (zero+t) t := le_congr (zero_add t).eqSymm (.eqRefl _) (le_refl t)
  have mid := subMat_subMat Y p zero (b+p) t zero zero b t r c
  have last := subMat_subMat Y p zero (b+p) t b zero p t (le_refl _) c
  ipra_rw [add_zero p,add_zero zero] at mid using [subst_matEq,subst_subMat]
  ipra_rw [add_zero zero] at last using [subst_matEq,subst_subMat]
  exact matEq_symm (matEq_trans (matEq_vcat_subMat Y p (b+p) t)
    (matEq_vcatMat (matEq_refl _ p t) (matEq_trans (matEq_vcat_subMat _ b p t)
      (matEq_vcatMat mid last))))

#print axioms action
#print axioms stack_rows

end LeanProofs.IPRA.Analysis.RationalSplitColumn
