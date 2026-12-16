import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitWidth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedProjection

/-! # Splitting a free integral lattice along a rational kernel

The integral image map B with section H gives a projection I − H B
onto the kernel. Apply the image construction once more to this
projection. The two bases assemble into mutually inverse integral
matrices. Cyclicity of trace gives the sum of their widths. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalIntegralSplitting

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (projection rank sectionOf selected read readMap)
open RationalKernelComplement (complement kernel integral)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H B J A L D b m p q : PTm n}

def splitting (P K H A B D b m p q : PTm n) :=
  m ≐ p+q ⋏ integerRect K m p ⋏ integerRect H m q ⋏ integerRect A p m ⋏ integerRect B q m ⋏
  matEq (matMul P K b m p) (zeroMat b p) b p ⋏ matEq (matMul D P q b m) B q m ⋏
  matEq (matMul (vcatMat A B p q m) (hcatMat K H m p q) (p+q) m (p+q))
    (identityMat (p+q)) (p+q) (p+q) ⋏
  matEq (matMul (hcatMat K H m p q) (vcatMat A B p q m) m (p+q) m) (identityMat m) m m

theorem assemble (first : Γ ⊢[PRAAx] projection P B H b m q)
    (dp : Γ ⊢[PRAAx] matEq (matMul D P q b m) B q m)
    (second : Γ ⊢[PRAAx] projection (complement H B m q) A J m m p)
    (la : Γ ⊢[PRAAx] matEq (matMul L (complement H B m q) p m m) A p m) :
    Γ ⊢[PRAAx] splitting P (kernel H B J m q p) H A B D b m p q := by
  have bh := first.andE₂.andE₂.andE₁
  have h := RationalKernelComplement.restrict bh second la
  ipra_rcases h as ⟨ak,ah,bk,sm⟩
  have xy := RationalSplitBlocks.left ak ah bk bh
  have yx := RationalSplitBlocks.right sm
  have ik := integer_mul (integral first.andE₁ first.andE₂.andE₁) second.andE₂.andE₁
  refine .andI (RationalSplitWidth.width yx xy) (.andI ik (.andI first.andE₂.andE₁
    (.andI second.andE₁ (.andI first.andE₁ (.andI ?_ (.andI dp (.andI xy yx)))))))
  refine matEq_trans (matMul_congr_left _ b m p (matEq_symm first.andE₂.andE₂.andE₂)) ?_
  exact matEq_trans (matMul_assoc _ B _ b q m p)
    (matEq_trans (matMul_congr_right _ b q p bk) (matMul_zero_right b q p _))

def proj (P b m : PTm n) :=
  complement (sectionOf P b m) (RationalIntegralProjection.map P b m) m (rank P b m)
def nullity (P b m : PTm n) := rank (proj P b m) m m
def head (P b m : PTm n) :=
  kernel (sectionOf P b m) (RationalIntegralProjection.map P b m) (sectionOf (proj P b m) m m)
    m (rank P b m) (nullity P b m)
def coords (P b m : PTm n) := RationalIntegralProjection.map (proj P b m) m m

theorem construct (P b m : PTm n) :
    Γ ⊢[PRAAx] splitting P (head P b m) (sectionOf P b m) (coords P b m)
      (RationalIntegralProjection.map P b m) (readMap P b m) b m (nullity P b m) (rank P b m) :=
  assemble (selected P b m) (read P b m) (selected (proj P b m) m m) (read (proj P b m) m m)

#print axioms construct

end LeanProofs.IPRA.Analysis.RationalIntegralSplitting
