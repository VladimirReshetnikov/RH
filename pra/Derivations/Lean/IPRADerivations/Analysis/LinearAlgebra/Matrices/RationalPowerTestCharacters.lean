import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacterMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacterSum

/-! # Propagating character equalities through a symmetrized power

Two common transition tables, for the base and its metric adjoint,
suffice for every degree. The tables may be different. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMetricTraceInequalities (powerTest rectMetricAdjoint rectMetricAdjoint_pair powerTest_of_pair)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c d e f : PTm 2}
  {K x y z w u v m b A B G H T S P Q : PTm n}

theorem powerTest_mul (A P k : PTm n) (g : Γ ⊢[PRAAx] nonzero (determinant G m)) :
    Γ ⊢[PRAAx] matEq (matMul (powerTest G A m k) P m m m)
      (matAdd (moment A P m k) (moment (rectMetricAdjoint G G A m m) P m k) m m) m m :=
  matEq_trans (matMul_congr_left P m m m (powerTest_of_pair k g (rectMetricAdjoint_pair G G A m m g)))
    (matMul_add_left _ _ _ _ _ _)

theorem characters_powerTest (k : PTm n) (h : Γ ⊢[PRAAx] characters U V K P Q m b x y)
    (g : Γ ⊢[PRAAx] nonzero (determinant G m)) (g' : Γ ⊢[PRAAx] nonzero (determinant H b))
    (a : Γ ⊢[PRAAx] transition U d A K m x w) (a' : Γ ⊢[PRAAx] transition V d B K b y w)
    (d₁ : Γ ⊢[PRAAx] transition U e (rectMetricAdjoint G G A m m) K m x u)
    (d₂ : Γ ⊢[PRAAx] transition V e (rectMetricAdjoint H H B b b) K b y u) :
    Γ ⊢[PRAAx] characters U V K (matMul (powerTest G A m k) P m m m)
      (matMul (powerTest H B b k) Q b b b) m b x y :=
  characters_congr (matEq_symm (powerTest_mul A P k g)) (matEq_symm (powerTest_mul B Q k g'))
    (characters_add (moment_characters k h a a') (moment_characters k h d₁ d₂))

#print axioms powerTest_mul
#print axioms characters_powerTest

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
