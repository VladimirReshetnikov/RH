import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedShear

/-! # Reading a pair of cleared arrows in a shear frame

Undo the scalar first, then change coordinates on the appropriate
side of each arrow. Swapping the input matrices and changing the
shear gives exactly the two crossed products. This identity holds
for arbitrary matrices S and T. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_refl)
open RationalIndependentColumns (complement subst_complement)
open RationalLocalModuleLength (pInvPow subst_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq)
open RationalMatrixValuation (clear_power_inverse)
open RationalRadicalConjugacy (shear subst_shear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b r U B : PTm n}

def undoPower (p a S m : PTm n) := scaleMat (pInvPow p a) S m m
def readForward (p a m M S : PTm n) := matMul (shear M m) (undoPower p a S m) m m m
def readBackward (p a m M T : PTm n) := matMul (undoPower p a T m) (complement M m) m m m

ipra_subst undoPower [subst_scaleMat,subst_pInvPow]
ipra_subst readForward [subst_matMul,subst_shear,subst_undoPower]
ipra_subst readBackward [subst_matMul,subst_undoPower,subst_complement]

theorem read_unscaled (p a z S T : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] matEq (undoPower p a S m) (matMul (complement M m) G m m m) m m ⋏
      matEq (undoPower p a T m) (matMul F (shear M m) m m m) m m := by
  intro M G F
  have inv := (fractionalMove_inverse p a z ub).andE₁
  unfold G F readForward readBackward
  refine .andI ?_ ?_ <;> ipra_mat_mul [inv]

theorem read_arrows (a z S T : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] matEq S (clearPower p a (matMul (complement M m) G m m m) m) m m ⋏
      matEq T (clearPower p a (matMul F (shear M m) m m m) m) m m := by
  have h := read_unscaled p a z S T ub
  exact .andI (matEq_trans (matEq_symm (clear_power_inverse a S m m hp))
    (scaleMat_congr_matEq (rationalEq_refl _) h.andE₁))
    (matEq_trans (matEq_symm (clear_power_inverse a T m m hp))
      (scaleMat_congr_matEq (rationalEq_refl _) h.andE₂))

theorem read_crossed (p a z S T N : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] matEq (readForward p a m N T) (crossPlus N F M m) m m ⋏
      matEq (readBackward p a m N S) (crossMinus M G N m) m m := by
  have h := read_unscaled p a z S T ub
  exact .andI (matEq_trans (matMul_congr_right (shear N m) m m m h.andE₂)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) (matMul_congr_left (complement N m) m m m h.andE₁)

theorem read_crossed_code (p a z S T N : PTm n)
    (ub : Γ ⊢[PRAAx] matEq (matMul U B r m b) (zeroMat r b) r b) :
    let M := fractionalMove p a B U z m b r
    let G := readForward p a m M S
    let F := readBackward p a m M T
    Γ ⊢[PRAAx] readForward p a m N T ≐ crossPlus N F M m ⋏
      readBackward p a m N S ≐ crossMinus M G N m := by
  have h := read_crossed p a z S T N ub
  exact .andI (product_code h.andE₁) (product_code h.andE₂)

#print axioms read_unscaled
#print axioms read_arrows
#print axioms read_crossed
#print axioms read_crossed_code

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
