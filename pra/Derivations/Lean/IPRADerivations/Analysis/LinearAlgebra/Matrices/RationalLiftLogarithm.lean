import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressionEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftMultiplier
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPower

/-! # Archimedean price of the common multiplier

If the lifted energy increases by at most x², the determinant of the
compression costs at most k log x. A scalar correction M per column
changes this bound to k (log x + log |M|).
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (positive)
open RationalLocalInversion (scaleMat)
open RationalLogarithmRate (under under_abs_le under_scalar_power under_power_majorant)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k x M D : PTm n} {a b : ZT n}

theorem under_compression (hd : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (compressed H V U m k) k))
    (bound : Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (compressed H V U m k) k)) (power x k))
    (small : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a) :
    let d := determinant (compressed H V U m k) k
    Γ ⊢[PRAAx] under (zabs (numeratorOf d)) (denominatorOf d) D (ZT.ofNat k*a) :=
  under_abs_le nz bound (under_scalar_power k hd small)

theorem under_multiplier (hd : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (compressed H V U m k) k))
    (bound : Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant (compressed H V U m k) k)) (power x k))
    (small : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (other : Γ ⊢[PRAAx] under (zabs (numeratorOf M)) (denominatorOf M) D b) :
    let q := multiplier H V U m k M
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*(a+b)) :=
  under_power_majorant hd nz bound small other

theorem under_multiplier_of_energy (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H (matMul U V m m k) m k)
      (scaleMat (multiply x x) (metricGram H V m k) k k) k)
    (small : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (other : Γ ⊢[PRAAx] under (zabs (numeratorOf M)) (denominatorOf M) D b) :
    let q := multiplier H V U m k M
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat k*(a+b)) :=
  under_multiplier hd (compressed_nonzero hg ha)
    (abs_determinant_le_of_energy hs hp hg hx bound) small other

#print axioms under_compression
#print axioms under_multiplier
#print axioms under_multiplier_of_energy

end LeanProofs.IPRA.Analysis.RationalLiftCompression
