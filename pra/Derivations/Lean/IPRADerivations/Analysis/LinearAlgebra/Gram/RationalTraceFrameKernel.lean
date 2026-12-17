import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameSpan

/-! # Restrict frame identities to the common kernel of two matrices -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameSpan

open_ipra

open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matEq_hcatMat
  matMul_zero_right zeroMat)
open RationalFrameTransport (family)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {D A B C S X Y T L U E O V W Z F K Q : PTm n}
variable {b d e j m p t w : PTm n}

theorem drop_correction (A L : PTm n)
    (zero : Γ ⊢[PRAAx] matEq (matMul T C e b p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (matMul (matAdd A (matMul L T d e b) d b) C d b p)
      (matMul A C d b p) d p := by
  have gone := matEq_trans (matMul_assoc L T C d e b p)
    (matEq_trans (matMul_congr_right L d e p zero) (matMul_zero_right d e p L))
  exact matEq_trans (matMul_add_left A _ C d b p)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ d p) gone) (matAdd_zero_right _ d p))

def modulo (D E O B W X Y S T d j b w e : PTm n) :=
  matEq (matMul D (matMul E O d j b) d d b)
    (matAdd (matAdd (matMul B W d w b) (matMul X S d b b) d b) (matMul Y T d e b) d b) d b

theorem restrict (src : Γ ⊢[PRAAx] modulo D E O B W X Y S T d j b w e)
    (val : Γ ⊢[PRAAx] matEq V (matMul O C j b p) j p)
    (s : Γ ⊢[PRAAx] matEq (matMul S C b b p) (zeroMat b p) b p)
    (tst : Γ ⊢[PRAAx] matEq (matMul T C e b p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (matMul D (matMul E V d j p) d d p)
      (matMul B (matMul W C w b p) d w p) d p := by
  have read := matEq_trans (matMul_congr_right E d j p val)
    (matEq_symm (matMul_assoc E O C d j b p))
  refine matEq_trans (matMul_congr_right D d d p read)
    (matEq_trans (matEq_symm (matMul_assoc D _ C d d b p))
      (matEq_trans (matMul_congr_left C d b p src) ?_))
  exact matEq_trans (drop_correction _ Y tst)
    (matEq_trans (drop_correction _ X s) (matMul_assoc B W C d w b p))

theorem combine
    (first : Γ ⊢[PRAAx] matEq (matMul D U d d m) (matMul B Z d w m) d m)
    (second : Γ ⊢[PRAAx] matEq (matMul D (matMul E V d j p) d d p) (matMul B W d w p) d p) :
    Γ ⊢[PRAAx] matEq (matMul D (family E V U d j m p) d d (m+p))
      (matMul B (hcatMat Z W w m p) d w (m+p)) d (m+p) :=
  matEq_trans (matMul_hcat_right D U _ d d m p)
    (matEq_trans (matEq_hcatMat first second) (matEq_symm (matMul_hcat_right B Z W d w m p)))

theorem restore
    (h : Γ ⊢[PRAAx] matEq (matMul (matSub Q (matMul K F d t d) d d) A d d p) Z d p) :
    Γ ⊢[PRAAx] matEq (matMul Q A d d p)
      (matAdd Z (matMul K (matMul F A t d p) d t p) d p) d p := by
  have diff := matEq_trans (matEq_symm (matMul_sub_left Q _ A d d p)) h
  exact matEq_trans (matEq_symm (matAdd_sub_cancel _ _ d p))
    (matAdd_congr_matEq diff (matMul_assoc K F A d t d p))

#print axioms restrict
#print axioms combine
#print axioms restore

end LeanProofs.IPRA.Analysis.PairedDiscriminants.FrameSpan
