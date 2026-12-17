import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrigin
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin

/-! # The identity coefficient in a finite isometric action

An idempotent isometry of a positive definite space is the identity.
This recovers the identity law from the multiplication rule for the
action, including when the dimension is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args permutation permutation_zero total_pos)
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (isometries isometry_at idempotent)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted delta difference weighted_complement)
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A m N x u q p d f : PTm n} {U a b : PTm 2}

theorem idempotent_fixes_metric (iso : Γ ⊢[PRAAx] isMetricIsometry G A m)
    (idem : Γ ⊢[PRAAx] idempotent A m) :
    Γ ⊢[PRAAx] matEq (matMul G A m m m) G m m := by
  let B := matMul (transpose A m m) G m m m
  exact matEq_trans (matMul_congr_left A m m m (matEq_symm iso))
      (matEq_trans (matMul_assoc B A A m m m m)
        (matEq_trans (matMul_congr_right B m m m idem) iso))

theorem idempotent_isometry (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (iso : Γ ⊢[PRAAx] isMetricIsometry G A m)
    (idem : Γ ⊢[PRAAx] idempotent A m) : Γ ⊢[PRAAx] matEq A (identityMat m) m m := by
  let L := ratInv G m
  have split : Γ ⊢[PRAAx] matEq (matMul L G m m m) (identityMat m) m m :=
    ratInv_mul_left G m (symmetric_positive_nonzero _ _ gs gp)
  have fixed := idempotent_fixes_metric iso idem
  exact matEq_trans (matEq_symm (matMul_id_left A m m))
    (matEq_trans (matMul_congr_left A m m m (matEq_symm split))
      (matEq_trans (matMul_assoc L G A m m m m)
        (matEq_trans (matMul_congr_right L m m m fixed) split)))

theorem action_origin (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G N m x) (act : Γ ⊢[PRAAx] leftAction U a b N m x u)
    (pos : Γ ⊢[PRAAx] le one N) (e : Γ ⊢[PRAAx] inst2 a zero (pairT zero u) ≐ zero) :
    Γ ⊢[PRAAx] matEq (inst2 U zero x) (identityMat m) m m := by
  have sq := action_mul (g := zero) (h := zero) act pos pos
  ipra_rw [e] at sq using [subst_matEq,subst_inst2]
  exact idempotent_isometry gs gp (isometry_at iso pos) (matEq_symm sq)

theorem ProjectionData.weighted_action {D : ProjectionData n} {H E X s r : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) b (total q p d f) m x (args q p d f))
    (test : Γ ⊢[PRAAx] D.estimates U G H E X m s r (total q p d f) x) :
    Γ ⊢[PRAAx] matEq E (weighted (difference delta D.coeff) U (total q p d f) D.coeffArg x m) m m := by
  have pos := total_pos d f hq hp
  exact weighted_complement pos (action_origin gs gp iso act pos (permutation_zero hq hp pos))
    test.andE₂.andE₁

#print axioms idempotent_fixes_metric
#print axioms idempotent_isometry
#print axioms action_origin
#print axioms ProjectionData.weighted_action

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
