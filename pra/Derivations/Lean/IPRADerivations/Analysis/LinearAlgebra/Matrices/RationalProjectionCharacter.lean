import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralConvolution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolutionAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentralTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularComplement

/-! # The regular character of two complementary projections

The two moment estimates identify the bad projections. Complement
their coefficients, then convolve. This computes the product on the
given space and an idempotent on a single copy of the regular space.
The latter supplies the trace weights with denominator the group
order, independently of the multiplicities in the given space. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total permutation)
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (traceExpansion)
open RationalIndependentColumns (idempotent subst_idempotent idempotent_congr product_idempotent isometries)
open RationalMatrixAlgebra
open RationalMatrixAverages (delta difference weighted weighted_product)
open RationalSymmetricFactorization (symmetric positivePivots)
open Regular (central centralKernel kernel_product kernel_commutes convolution convolutionData
  central_delta central_difference central_convolution central_expansion action data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D J : ProjectionData n}
variable {q p d f G H E F X m s b y : PTm n} {U : PTm 2}

def regularTest (D : ProjectionData n) (N u : PTm n) :=
  central D.coeff N u D.coeffArg ⋏ D.kernelModel N u

def keep (D : ProjectionData n) := difference delta D.coeff
def pairCoeff (D J : ProjectionData n) := convolution (permutation true) D.keep J.keep
def pairArg (D J : ProjectionData n) (N u : PTm n) := convolutionData N u D.coeffArg J.coeffArg

def regularProduct (D J : ProjectionData n) (N u : PTm n) :=
  centralKernel (D.pairCoeff J) N u (D.pairArg J N u)

theorem keep_central (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (src : Γ ⊢[PRAAx] D.regularTest (total q p d f) (args q p d f)) :
    Γ ⊢[PRAAx] central D.keep (total q p d f) (args q p d f) D.coeffArg :=
  central_difference (central_delta d f _ hq hp) src.andE₁

theorem pair_idempotent (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] D.regularTest (total q p d f) (args q p d f))
    (j : Γ ⊢[PRAAx] J.regularTest (total q p d f) (args q p d f))
    (first : Γ ⊢[PRAAx] D.estimates U G H E X m s b (total q p d f) y)
    (second : Γ ⊢[PRAAx] J.estimates U G H F X m s b (total q p d f) y) :
    let N := total q p d f
    Γ ⊢[PRAAx] idempotent (D.regularProduct J N (args q p d f)) (one*N) := by
  intro N
  ipra_rw [one_mul N] using [subst_idempotent]
  have i := good_idempotent hq hp a.andE₂ first
  have k := good_idempotent hq hp j.andE₂ second
  have comm := kernel_commutes J.keep J.coeffArg hq hp (keep_central hq hp a)
  exact idempotent_congr (kernel_product D.keep J.keep d f D.coeffArg J.coeffArg hq hp)
    (product_idempotent i k comm)

theorem pair_expansion (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (a : Γ ⊢[PRAAx] D.regularTest (total q p d f) (args q p d f))
    (j : Γ ⊢[PRAAx] J.regularTest (total q p d f) (args q p d f))
    (first : Γ ⊢[PRAAx] D.estimates U G H E X m s b (total q p d f) y)
    (second : Γ ⊢[PRAAx] J.estimates U G H F X m s b (total q p d f) y) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] traceExpansion U (action (permutation true)) (matMul E F m m m)
      (D.regularProduct J N u) (natCode N) m (one*N) N y (data one N u) := by
  intro N u
  have e := weighted_action hq hp gs gp iso act first
  have h := weighted_action hq hp gs gp iso act second
  have centralPair := central_convolution hq hp (keep_central hq hp a) (keep_central hq hp j)
  exact central_expansion hq hp centralPair
    (matEq_trans (matMul_congr_left F m m m e)
      (matEq_trans (matMul_congr_right _ m m m h)
        (weighted_product D.keep J.keep D.coeffArg J.coeffArg act)))

#print axioms keep_central
#print axioms pair_idempotent
#print axioms pair_expansion

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
