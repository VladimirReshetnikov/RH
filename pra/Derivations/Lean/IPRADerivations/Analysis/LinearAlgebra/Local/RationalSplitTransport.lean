import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralSplitting

/-! # Transporting a kernel splitting along a column family -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (integerRect integer_vcat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K H A B D b m p q W L a F : PTm n}

/-- The adapted columns admit a left inverse and recover W by integral coordinates. -/
theorem adapted (h : Γ ⊢[PRAAx] splitting P K H A B D b m p q)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W m a m) (identityMat m) m m) :
    let V := hcatMat (matMul W K a m p) (matMul W H a m q) a p q
    let U := vcatMat A B p q m
    Γ ⊢[PRAAx] matEq (matMul (matMul U L (p+q) m a) V (p+q) a (p+q))
      (identityMat (p+q)) (p+q) (p+q) ⋏
      matEq (matMul V U a (p+q) m) W a m ⋏ integerRect U (p+q) m := by
  unfold splitting at h
  ipra_rcases h as ⟨_,_,_,ia,ib,_,_,xy,yx⟩
  let X := hcatMat K H m p q
  let U := vcatMat A B p q m
  have cols := matEq_symm (matMul_hcat_right (Γ := Γ) W K H a m p q)
  have lx := matEq_trans (matMul_congr_right L m a (p+q) cols)
    (matEq_trans (matEq_symm (matMul_assoc L W X m a m (p+q)))
      (matEq_trans (matMul_congr_left X m m (p+q) inv) (matMul_id_left X m (p+q))))
  refine .andI ?_ (.andI ?_ (integer_vcat ia ib))
  · exact matEq_trans (matMul_assoc U L _ (p+q) m a (p+q))
      (matEq_trans (matMul_congr_right U (p+q) m (p+q) lx) xy)
  exact matEq_trans (matMul_congr_left U a (p+q) m cols)
    (matEq_trans (matMul_assoc W X U a m (p+q) m)
      (matEq_trans (matMul_congr_right W a m m yx) (matMul_id_right W a m)))

theorem adapted_kernel (h : Γ ⊢[PRAAx] splitting P K H A B D b m p q)
    (fac : Γ ⊢[PRAAx] matEq (matMul F W b a m) P b m) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul W K a m p) b a p) (zeroMat b p) b p := by
  unfold splitting at h
  ipra_rcases h as ⟨_,_,_,_,_,pk,_⟩
  exact matEq_trans (matEq_symm (matMul_assoc F W K b a m p))
    (matEq_trans (matMul_congr_left K b m p fac) pk)

#print axioms adapted
#print axioms adapted_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
