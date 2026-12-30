import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTestCharacters
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedCharacterMoments

/-! # Comparing all mixed powers of a symmetrized test

Induct on the number of test factors. Each step propagates the
character comparison separately through the base and adjoint powers.
The number of transition tables is independent of both exponents
and of the symmetrization degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
set_option maxRecDepth 23600

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalArgmin (rationalEq rationalEq_congr)
open RationalCyclicAction (commutes power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMetricTraceInequalities (powerTest subst_powerTest rectMetricAdjoint subst_rectMetricAdjoint)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c d e f : PTm 2}
  {K x y z w u v m b A B G H T S P Q : PTm n}

theorem powerTest_moment_characters (k i : PTm n) (h : Γ ⊢[PRAAx] characters U V K P Q m b x y)
    (g : Γ ⊢[PRAAx] nonzero (determinant G m)) (g' : Γ ⊢[PRAAx] nonzero (determinant H b))
    (a : Γ ⊢[PRAAx] transition U d A K m x w) (a' : Γ ⊢[PRAAx] transition V d B K b y w)
    (d₁ : Γ ⊢[PRAAx] transition U e (rectMetricAdjoint G G A m m) K m x u)
    (d₂ : Γ ⊢[PRAAx] transition V e (rectMetricAdjoint H H B b b) K b y u) :
    Γ ⊢[PRAAx] characters U V K (moment (powerTest G A m k) P m i)
      (moment (powerTest H B b k) Q b i) m b x y := by
  ipra_binduct i using [subst_characters,subst_moment,subst_powerTest]
  · exact characters_congr (matEq_symm (moment_zero _ _ _)) (matEq_symm (moment_zero _ _ _)) h
  · ipra_step [ih] with [g,g',a,a',d₁,d₂] using [subst_characters,subst_moment,subst_powerTest,
      subst_transition,subst_rectMetricAdjoint,subst_nonzero,subst_determinant]
    exact characters_congr (matEq_symm (moment_succ _ _ _ _)) (matEq_symm (moment_succ _ _ _ _))
      (characters_powerTest (Syn.shift k) ih g g' a a' d₁ d₂)

theorem powerTest_mixed_moments (k i j : PTm n) (h : Γ ⊢[PRAAx] characters U V K P Q m b x y)
    (g : Γ ⊢[PRAAx] nonzero (determinant G m)) (g' : Γ ⊢[PRAAx] nonzero (determinant H b))
    (a : Γ ⊢[PRAAx] transition U d A K m x w) (a' : Γ ⊢[PRAAx] transition V d B K b y w)
    (d₁ : Γ ⊢[PRAAx] transition U e (rectMetricAdjoint G G A m m) K m x u)
    (d₂ : Γ ⊢[PRAAx] transition V e (rectMetricAdjoint H H B b b) K b y u)
    (t : Γ ⊢[PRAAx] transition U f T K m x v) (t' : Γ ⊢[PRAAx] transition V f S K b y v)
    (l : Γ ⊢[PRAAx] matEq T (weighted c U K z x m) m m)
    (r : Γ ⊢[PRAAx] matEq S (weighted c V K z y b) b b)
    (pt : Γ ⊢[PRAAx] commutes T P m) (qs : Γ ⊢[PRAAx] commutes S Q b) :
    let X := powerTest G A m k
    let Y := powerTest H B b k
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul P (matMul (power X m i) (power T m (succ j)) m m m) m m m) m)
      (matTrace (matMul Q (matMul (power Y b i) (power S b (succ j)) b b b) b b b) b) := by
  intro X Y
  have pair := powerTest_moment_characters k i (moment_characters j h t t') g g' a a' d₁ d₂
  exact rationalEq_congr
    ((mixed_moment_trace X i j pt).eqTrans (matTrace_congr_matEq (matMul_congr_left _ m m m l))).eqSymm
    ((mixed_moment_trace Y i j qs).eqTrans (matTrace_congr_matEq (matMul_congr_left _ b b b r))).eqSymm
    (weighted_characters c z pair)

#print axioms powerTest_moment_characters
#print axioms powerTest_mixed_moments

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
