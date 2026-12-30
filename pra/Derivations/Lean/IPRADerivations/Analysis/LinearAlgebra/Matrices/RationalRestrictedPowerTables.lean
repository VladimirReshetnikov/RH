import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTestTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedMixedTrace

/-! # Mixed trace comparison with multiplication tables on summands

The tables act on the selected coordinates. Compress only the
two trace tests. For products with a positive second exponent the
comparison lifts to the full spaces, including at first exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 24300

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra


open RationalArgmin (rationalEq rationalEq_congr)
open RationalCyclicAction (commutes power)
open RationalInvariantSubspace (restrict extension commutes_restrict_of_extension trace_extension_powers)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMetricTraceInequalities (powerTest)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c d e f : PTm 2}
  {K x y z w u v m b B L r G A T B' L' s H A' S P Q : PTm n}

def testModel (U c d e f : PTm 2) (K x z w u v B L m r G A T : PTm n) :=
  matEq (matMul L B r m r) (identityMat r) r r ⋏ nonzero (determinant G r) ⋏
  testTables U c d e f K x z w u v r G A T

ipra_subst testModel [subst_matEq,subst_matMul,subst_identityMat,subst_nonzero,
  subst_determinant,subst_testTables]

theorem compare_on_summands (k i j : PTm n)
    (l : Γ ⊢[PRAAx] testModel U c d e f K x z w u v B L m r G A T)
    (l' : Γ ⊢[PRAAx] testModel V c d e f K y z w u v B' L' b s H A' S)
    (pt : Γ ⊢[PRAAx] commutes (extension B L T m r) P m)
    (qs : Γ ⊢[PRAAx] commutes (extension B' L' S b s) Q b)
    (h : Γ ⊢[PRAAx] characters U V K (restrict B L P m r) (restrict B' L' Q b s) r s x y) :
    let X := extension B L (powerTest G A r k) m r
    let Y := extension B' L' (powerTest H A' s k) b s
    Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul P (matMul (power X m i) (power (extension B L T m r) m (succ j)) m m m) m m m) m)
      (matTrace (matMul Q (matMul (power Y b i) (power (extension B' L' S b s) b (succ j)) b b b) b b b) b) := by
  unfold testModel at l l'
  ipra_rcases l as ⟨ret,g,t⟩
  ipra_rcases l' as ⟨ret',g',t'⟩
  exact rationalEq_congr (trace_extension_powers P (powerTest G A r k) T i j ret).eqSymm
    (trace_extension_powers Q (powerTest H A' s k) S i j ret').eqSymm
    (compare_from_tables k i j h g g' t t'
      (commutes_restrict_of_extension ret pt) (commutes_restrict_of_extension ret' qs))

#print axioms compare_on_summands

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
