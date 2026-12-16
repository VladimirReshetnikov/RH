import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnAction

/-! # A unitriangular isometry of a split metric -/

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
open RationalLiftChainExchange (metricGram_id_basis)
open RationalBlockMatrices (subMat)

theorem preserve (R A J t : PTm n)
    (hd : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b)
    (ht : Γ ⊢[PRAAx] matEq (transpose D p b) (matMul G B b b p) b p)
    (hc : Γ ⊢[PRAAx] matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p) :
    let q := p+(b+p)
    let W := metric G p b
    let U := shear D C B p b
    let X := stack R A J p b t
    Γ ⊢[PRAAx] matEq (metricGram W (matMul U X q q t) q t) (metricGram W X q t) t t := by
  intro q W U X
  exact matEq_trans (metricGram_congr_matEq (matEq_refl W q q) (action D C B R A J p b t))
    (matEq_trans (gram G _ _ J p b t)
      (matEq_trans (isometry R A J t hd ht hc) (matEq_symm (gram G R A J p b t))))

theorem unitary
    (hd : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b)
    (ht : Γ ⊢[PRAAx] matEq (transpose D p b) (matMul G B b b p) b p)
    (hc : Γ ⊢[PRAAx] matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p) :
    let q := p+(b+p)
    let W := metric G p b
    Γ ⊢[PRAAx] matEq (metricGram W (shear D C B p b) q q) W q q := by
  intro q W
  let U := shear D C B p b
  let I := identityMat q
  have e := stack_rows (Γ := Γ) I p b q
  have eu := matEq_trans (matMul_congr_right U q q q e) (matMul_id_right U q q)
  have w := matEq_refl (Γ := Γ) W q q
  have h := preserve (subMat I zero zero p q) (subMat I p zero b q) (subMat I (p+b) zero p q)
    q hd ht hc
  exact matEq_trans (metricGram_congr_matEq w (matEq_symm eu))
    (matEq_trans h (matEq_trans (metricGram_congr_matEq w e) (metricGram_id_basis W q)))

#print axioms unitary

end LeanProofs.IPRA.Analysis.RationalSplitColumn
