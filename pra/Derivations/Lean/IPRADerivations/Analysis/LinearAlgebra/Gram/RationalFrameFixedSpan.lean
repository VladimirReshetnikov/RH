import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorMetric

/-! # A common fixed space is closed under sums of column spans -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matEq_hcatMat)
open RationalMatrixDistributivity (matMul_add_right)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X P C D Z q t r s : PTm n}

theorem fixed_span {Y : PTm n} (x : Γ ⊢[PRAAx] matEq (matMul B X q q t) Y q t)
    (p : Γ ⊢[PRAAx] matEq (matMul B P q q r) P q r)
    (target : Γ ⊢[PRAAx] matEq (matAdd (matMul Y C q t s) (matMul P D q r s) q s) Z q s)
    (e : Γ ⊢[PRAAx] matEq (matAdd (matMul X C q t s) (matMul P D q r s) q s) Z q s) :
    Γ ⊢[PRAAx] matEq (matMul B Z q q s) Z q s := by
  refine matEq_trans (matMul_congr_right B q q s (matEq_symm e))
    (matEq_trans (matMul_add_right B _ _ q q s) (matEq_trans ?_ target))
  exact matAdd_congr_matEq (matEq_trans (matEq_symm (matMul_assoc B X C q q t s))
    (matMul_congr_left C q t s x)) (factor_fixed p (matEq_refl _ q s))

theorem fixed_combination (x : Γ ⊢[PRAAx] matEq (matMul B X q q t) X q t)
    (p : Γ ⊢[PRAAx] matEq (matMul B P q q r) P q r)
    (e : Γ ⊢[PRAAx] matEq (matMul (hcatMat X P q t r) C q (t+r) s) Z q s) :
    Γ ⊢[PRAAx] matEq (matMul B Z q q s) Z q s :=
  factor_fixed (matEq_trans (matMul_hcat_right B X P q q t r) (matEq_hcatMat x p)) e

#print axioms fixed_span
#print axioms fixed_combination

end LeanProofs.IPRA.Analysis.RationalSplitColumn
