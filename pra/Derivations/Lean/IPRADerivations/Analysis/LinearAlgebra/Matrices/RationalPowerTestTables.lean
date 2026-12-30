import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTestMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionMoments

/-! # Fixed transition data for all symmetrized mixed moments

Only the two representation programs, their arguments and the
matrix dimensions may differ. Use the same three transition rules
and the same expansion of the last factor on the two sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalArgmin (rationalEq)
open RationalCyclicAction (commutes power)
open RationalMatrixAlgebra (matMul matEq subst_matEq)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMetricTraceInequalities (powerTest rectMetricAdjoint subst_rectMetricAdjoint)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (leftAction)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c d e f : PTm 2}
  {K x y z w u v m b A B G H T S P Q : PTm n}

def testTables (U c d e f : PTm 2) (K x z w u v m G A T : PTm n) :=
  transition U d A K m x w ⋏
  transition U e (rectMetricAdjoint G G A m m) K m x u ⋏
  transition U f T K m x v ⋏
  matEq T (weighted c U K z x m) m m

ipra_subst testTables [subst_transition,subst_rectMetricAdjoint,subst_matEq,subst_weighted]

theorem testTables_of_action {p q : PTm 2}
    (act : Γ ⊢[PRAAx] leftAction U p q K m x v)
    (a : Γ ⊢[PRAAx] matEq A (weighted d U K w x m) m m)
    (da : Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G A m m) (weighted e U K u x m) m m)
    (t : Γ ⊢[PRAAx] matEq T (weighted c U K z x m) m m) :
    Γ ⊢[PRAAx] testTables U c (shiftWeights q d) (shiftWeights q e) (shiftWeights q c)
      K x z (pairT v w) (pairT v u) (pairT v z) m G A T :=
  .andI (transition_of_action act a) (.andI (transition_of_action act da)
    (.andI (transition_of_action act t) t))

theorem compare_from_tables (k i j : PTm n)
    (h : Γ ⊢[PRAAx] characters U V K P Q m b x y)
    (g : Γ ⊢[PRAAx] nonzero (determinant G m)) (g' : Γ ⊢[PRAAx] nonzero (determinant H b))
    (l : Γ ⊢[PRAAx] testTables U c d e f K x z w u v m G A T)
    (r : Γ ⊢[PRAAx] testTables V c d e f K y z w u v b H B S)
    (pt : Γ ⊢[PRAAx] commutes T P m) (qs : Γ ⊢[PRAAx] commutes S Q b) :
    let X := powerTest G A m k
    let Y := powerTest H B b k
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul P (matMul (power X m i) (power T m (succ j)) m m m) m m m) m)
      (matTrace (matMul Q (matMul (power Y b i) (power S b (succ j)) b b b) b b b) b) := by
  unfold testTables at l r
  ipra_rcases l as ⟨a,b₁,t,x₁⟩
  ipra_rcases r as ⟨a',b₂,t',x₂⟩
  exact powerTest_mixed_moments k i j h g g' a a' b₁ b₂ t t' x₁ x₂ pt qs

#print axioms testTables_of_action
#print axioms compare_from_tables

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
