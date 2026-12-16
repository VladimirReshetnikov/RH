import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterNorm
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameAbsorption
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness

/-! # Use the same local norm bounds at two moments

Split the rational matrix into a principal term and an error.
Both bounds use the same gauge and scale. The denominator of
the local estimate is independent of the moment used to test it. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open RationalMetricTraceInequalities (hsNormSq hsInner_congr_matEq sum_of_quarter_bounds)
open RationalEnergyComparison (transfer_bound)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAlgebra (matEq)
open RationalAlgebra (multiply_congr)
open RationalBlockTriangular (matAdd)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H A E Z s P G W T U V t v L X Y b m : PTm n}

def normPart (H A s P G W T U V : PTm n) :=
  rationalLE (multiply (natCode (V*P*G)) (hsNormSq H H A s s)) (natCode (U*(W*T)))

ipra_subst normPart

theorem size_of_parts (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hg : Γ ⊢[PRAAx] le one (P*G)) (hv : Γ ⊢[PRAAx] le one V)
    (hl : Γ ⊢[PRAAx] le one L)
    (price : Γ ⊢[PRAAx] le (num 4*(L*U)) (t*(Y*V)))
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E s s) Z s s)
    (a : Γ ⊢[PRAAx] normPart H A s P G W T U V)
    (e : Γ ⊢[PRAAx] normPart H E s P G W T U V) :
    Γ ⊢[PRAAx] sizeTest H Z s P G L t (W*Y*T) := by
  have pos := le_congr (.eqRefl _) (mul_assoc V P G).eqSymm (Common.one_le_mul _ _ hv hg)
  have paid : Γ ⊢[PRAAx] le (num 4*(L*P*G)*(U*(W*T))) (t*(W*Y*T)*(V*P*G)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (P*G*W*T) price)
  exact .andI (le_congr (.eqRefl _) (mul_assoc L P G).eqSymm (Common.one_le_mul _ _ hl hg))
    (rationalLE_congr (multiply_congr (.eqRefl _) (hsInner_congr_matEq sum sum)) (.eqRefl _)
      (sum_of_quarter_bounds hs hp (transfer_bound pos a paid) (transfer_bound pos e paid)))

theorem frame_size_tests (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hg : Γ ⊢[PRAAx] le one (P*G)) (hv : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le (num 16) b) (hm : Γ ⊢[PRAAx] le (num 3) m)
    (hx : Γ ⊢[PRAAx] le one v) (hy : Γ ⊢[PRAAx] le one L)
    (price : Γ ⊢[PRAAx] le (L*X) (pw b (quo m (num 3))*(v*Y)))
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E s s) Z s s)
    (localBound : Γ ⊢[PRAAx] le (pw (U*v) two) (pw b m*pw (V*X) two))
    (a : Γ ⊢[PRAAx] normPart H A s P G W T U V)
    (e : Γ ⊢[PRAAx] normPart H E s P G W T U V) :
    Γ ⊢[PRAAx] sizeTest H Z s P G v (pw b m) (W*X*T) ⋏
      sizeTest H Z s P G L (pw b m) (W*Y*T) := by
  have cost := Frame.both hb hm hx localBound price
  exact .andI (size_of_parts hs hp hg hv hx cost.andE₁ sum a e)
    (size_of_parts hs hp hg hv hy cost.andE₂ sum a e)

#print axioms size_of_parts
#print axioms frame_size_tests

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
