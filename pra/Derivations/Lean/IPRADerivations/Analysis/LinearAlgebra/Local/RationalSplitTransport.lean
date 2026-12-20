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
    (matMul_inverse_pair_left X (p+q) inv)
  refine .andI ?_ (.andI ?_ (integer_vcat ia ib))
  · exact matEq_trans (matMul_replace_right U (p+q) lx) xy
  exact matEq_trans (matMul_congr_left U a (p+q) m cols)
    (matMul_inverse_pair_right W a yx)

theorem adapted_kernel (h : Γ ⊢[PRAAx] splitting P K H A B D b m p q)
    (fac : Γ ⊢[PRAAx] matEq (matMul F W b a m) P b m) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul W K a m p) b a p) (zeroMat b p) b p := by
  unfold splitting at h
  ipra_rcases h as ⟨_,_,_,_,_,pk,_⟩
  exact matEq_trans (matMul_replace_left K p fac) pk

#print axioms adapted
#print axioms adapted_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
