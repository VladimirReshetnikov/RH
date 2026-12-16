import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelColumns

/-! # Integral values on the image of a constrained lattice

The correction to R factors through the homogeneous constraint.
Evaluating on a lift therefore leaves just R applied to integral columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPairingValues

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matAdd matMul_zero_right matAdd_congr_matEq matAdd_zero_right)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat)
open RationalLevelColumns (lifts)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D V X Z G L R S W a b e m k p q : PTm n}

theorem values
    (src : Γ ⊢[PRAAx] lifts A B C D V X Z a b m k p)
    (ix : Γ ⊢[PRAAx] integerRect X m p) (iz : Γ ⊢[PRAAx] integerRect Z k p)
    (ir : Γ ⊢[PRAAx] integerRect R e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul G (hcatMat C D b m k) e b (m+k))
      (matAdd R (matMul L (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k)) :
    let T := matMul R (vcatMat X Z m k p) e (m+k) p
    Γ ⊢[PRAAx] integerRect T e p ⋏ matEq (matMul G V e b p) T e p := by
  let U := vcatMat X Z m k p
  have vanish := matEq_trans (matMul_assoc L (hcatMat A B a m k) U e a (m+k) p)
    (matEq_trans (matMul_congr_right L e a p src.andE₁) (matMul_zero_right e a p L))
  refine .andI (integer_mul ir (integer_vcat ix iz)) ?_
  refine matEq_trans (matMul_congr_right G e b p (matEq_symm src.andE₂)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc G _ U e b (m+k) p)) ?_
  refine matEq_trans (matMul_congr_left U e (m+k) p eq) ?_
  exact matEq_trans (matMul_add_left R _ U e (m+k) p)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ e p) vanish) (matAdd_zero_right _ e p))

theorem values_mul (iw : Γ ⊢[PRAAx] integerRect W e p)
    (eq : Γ ⊢[PRAAx] matEq (matMul G V e b p) W e p)
    (is : Γ ⊢[PRAAx] integerRect S p q) :
    Γ ⊢[PRAAx] integerRect (matMul W S e p q) e q ⋏
      matEq (matMul G (matMul V S b p q) e b q) (matMul W S e p q) e q :=
  .andI (integer_mul iw is) (matEq_trans (matEq_symm (matMul_assoc G V S e b p q))
    (matMul_congr_left S e p q eq))

#print axioms values
#print axioms values_mul

end LeanProofs.IPRA.Analysis.RationalPairingValues
