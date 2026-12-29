import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelPairAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Transferring regular idempotence to an action

The regular kernel detects convolution idempotence, which transfers
to every left action. Commutation with a test only requires the test
to commute with each action matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total permutation)
open RationalCyclicAction (commutes commute_mul)
open RationalIndependentColumns (isometries idempotent subst_idempotent idempotent_congr
  commute_complement)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f G m x N A : PTm n} {U : PTm 2}

namespace Regular

theorem weighted_kernel_idempotent {c : PTm 2} {w : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f))
    (idem : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w)
      (total q p d f)) :
    Γ ⊢[PRAAx] idempotent (weighted c U (total q p d f) w x m) m :=
  weighted_idempotent act ((kernel_idempotent_iff c d f w hq hp).iffMp idem)

end Regular

namespace ProjectionData

theorem pair_action_idempotent (D J : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m x (args q p d f))
    (idem : Γ ⊢[PRAAx] idempotent (D.regularProduct J (total q p d f) (args q p d f))
      (one*total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] idempotent (matMul (D.goodProjection U m N x) (J.goodProjection U m N x) m m m) m := by
  ipra_rw [one_mul (total q p d f)] at idem using [subst_idempotent]
  exact idempotent_congr (matEq_symm (D.pair_action J hq hp gs gp iso act))
    (Regular.weighted_kernel_idempotent hq hp act idem)

theorem commute_goodProjection (D : ProjectionData n) (h : Γ ⊢[PRAAx] preserves U A N m x) :
    Γ ⊢[PRAAx] commutes A (D.goodProjection U m N x) m :=
  commute_complement (commute_weighted D.coeff D.coeffArg h)

theorem commute_pair_action (D J : ProjectionData n) (h : Γ ⊢[PRAAx] preserves U A N m x) :
    Γ ⊢[PRAAx] commutes A (matMul (D.goodProjection U m N x) (J.goodProjection U m N x) m m m) m :=
  commute_mul (D.commute_goodProjection h) (J.commute_goodProjection h)

#print axioms Regular.weighted_kernel_idempotent
#print axioms pair_action_idempotent
#print axioms commute_goodProjection
#print axioms commute_pair_action

end ProjectionData

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
