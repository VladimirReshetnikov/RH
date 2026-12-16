import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuarterNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairWitness

/-! # Separate Hilbert–Schmidt bounds for a principal term and an error

Each estimate may use its own denominator. After both are scaled to
one quarter of the target, Cauchy–Schwarz controls the cross terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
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
variable {H A E Z s P G U V U' V' t v C : PTm n}

theorem separate_costs (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sum : Γ ⊢[PRAAx] matEq (matAdd A E s s) Z s s)
    (hg : Γ ⊢[PRAAx] le one (v*P*G))
    (hv : Γ ⊢[PRAAx] le one V) (hv' : Γ ⊢[PRAAx] le one V')
    (a : Γ ⊢[PRAAx] rationalLE (multiply (natCode V) (hsNormSq H H A s s)) (natCode U))
    (e : Γ ⊢[PRAAx] rationalLE (multiply (natCode V') (hsNormSq H H E s s)) (natCode U'))
    (price : Γ ⊢[PRAAx] le (num 4*(v*P*G)*U) (t*C*V))
    (price' : Γ ⊢[PRAAx] le (num 4*(v*P*G)*U') (t*C*V')) :
    Γ ⊢[PRAAx] sizeTest H Z s P G v t C :=
  .andI hg (rationalLE_congr (multiply_congr (.eqRefl _) (hsInner_congr_matEq sum sum))
    (.eqRefl _) (sum_of_quarter_bounds hs hp (transfer_bound hv a price) (transfer_bound hv' e price')))

#print axioms separate_costs

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
