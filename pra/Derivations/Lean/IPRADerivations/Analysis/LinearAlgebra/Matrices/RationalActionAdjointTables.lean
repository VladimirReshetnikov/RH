import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedAdjoints
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTestTables

/-! # Two expansions suffice for an action closed under adjoints

A common permutation of the generators determines the adjoint
coefficient vector. Translation then gives all three multiplication
tables required by the symmetrized tests. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 16200

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalMatrixAlgebra (matEq matEq_symm matEq_trans)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_congr_matEq
  rectMetricAdjoint_eq_of_pair)
open RationalPermutationSum (permutes)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (leftAction)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V p q a b c d : PTm 2}
  {N x y z w u v m A T G : PTm n}

theorem weighted_adjoint (g : Γ ⊢[PRAAx] nonzero (determinant G m))
    (perm : Γ ⊢[PRAAx] permutes a b N v) (pair : Γ ⊢[PRAAx] adjointList U V a N G m x y v)
    (h : Γ ⊢[PRAAx] matEq A (weighted d U N w x m) m m) :
    Γ ⊢[PRAAx] matEq (rectMetricAdjoint G G A m m)
      (weighted (pullWeights b d) V N (pairT v w) y m) m m :=
  matEq_trans (rectMetricAdjoint_congr_matEq h)
    (rectMetricAdjoint_eq_of_pair g (matEq_symm (adjoints_weighted d w perm pair)))

theorem testTables_of_adjoint_action (g : Γ ⊢[PRAAx] nonzero (determinant G m))
    (act : Γ ⊢[PRAAx] leftAction U p q N m x u)
    (perm : Γ ⊢[PRAAx] permutes a b N v) (pair : Γ ⊢[PRAAx] adjointList U U a N G m x x v)
    (h : Γ ⊢[PRAAx] matEq A (weighted d U N w x m) m m)
    (t : Γ ⊢[PRAAx] matEq T (weighted c U N z x m) m m) :
    Γ ⊢[PRAAx] testTables U c (shiftWeights q d) (shiftWeights q (pullWeights b d))
      (shiftWeights q c) N x z (pairT u w) (pairT u (pairT v w)) (pairT u z) m G A T :=
  testTables_of_action act h (weighted_adjoint g perm pair h) t

#print axioms weighted_adjoint
#print axioms testTables_of_adjoint_action

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
