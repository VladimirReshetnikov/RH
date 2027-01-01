import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDampingRate
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingCoordinateEnergy
import IPRADerivations.Combinatorics.WeightedTests.PermutationParameter
import IPRADerivations.Combinatorics.WeightedTests.PermutationInverse

/-! # A normalized filling matrix at a signed Gaussian node

Apply one fixed permutation to the scaled conjugate coordinates
before splitting them into the input matrices. The first field of v
is the scalar, leaving its second field for the permutation. The same rational
cut supplies the scalar radius in the matrix estimate and the
comparison with the radial Gaussian. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open LeanProofs.IPRA.PairedSum (fstB)
open ComplexLogarithmRemainder (normSq)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianFillingAction (coordinateCount subst_coordinateCount dimensions assignedDimensions
  radialTop radialDen radialDegree subst_radialDegree degree_le_radialDegree radialMatrix
  subst_radialMatrix radialFactor squaredGain_radial)
open GaussianGammaCanonicalExponent (constantF)
open GaussianMatrixEnergy (squaredGain)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRadialSplit (scale scale_positive)
open GaussianRationalMetric (squaredTolerance)
open RationalArithmetic (multiply)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (fillingValid retainedFillingCount)
open GaussianFillingCoordinateEnergy (matrices subst_matrices radius_guard_bounded)
open GaussianSignedNodes (step denominator subst_denominator axisSquareBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D F d M y N v B E L T U z : PTm n} {g σ τ : PTm 2}

def energy (F M z : PTm n) := ap2 (sumF axisSquareBody) (two * coordinateCount F M) z
def divisor (E z : PTm n) := denominator E z * denominator E z

def matrix (g perm : PTm 2) (D F d M y v B E L p z : PTm n) :=
  radialMatrix g D (matrices (fstB perm) F M v B E z) d y L (energy F M z) (divisor E z) p
    (radialDegree D d L (energy F M z) p)

ipra_subst energy
ipra_subst divisor
ipra_subst matrix

theorem divisor_positive (he : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z)) :
    Γ ⊢[PRAAx] le one (divisor E z) :=
  let h := Common.one_le_mul _ _ he hz
  Common.one_le_mul _ _ h h

theorem node_test (p : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (hf : Γ ⊢[PRAAx] dimensions F M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L)
    (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le one E) (hz : Γ ⊢[PRAAx] le one (step z))
    (inverse : Γ ⊢[PRAAx] Permutation.invAll σ τ (coordinateCount F M) v)
    (scalar : Γ ⊢[PRAAx] le (normSq (fstT v) * U) (T * (B*B))) :
    let S := energy F M z
    let Q := divisor E z
    let k := retainedFillingCount D d
    let a := radialTop L S Q p
    let b := radialDen p
    Γ ⊢[PRAAx] le one b ⋏
      squaredGain (matrix g σ D F d M y v B E L p z) k k
        (multiply (radialFactor g D d M N y T U L) (squaredTolerance a b)) ⋏
      realOrder constantF decayF (radiusPoint a b) (decayData S (scale L * Q)) := by
  intro S Q k a b
  have hq := divisor_positive he hz
  have lower := GaussianEulerDecayLowerCut.dyadic S _ p (Common.one_le_mul _ _ (scale_positive L) hq)
  have mass := radius_guard_bounded (fstB σ) (fstB τ) F M v T U hb he hz hu
    (Permutation.invAll_fstB z inverse) scalar
  exact .andI lower.andE₁ (.andI
    (squaredGain_radial p hd hn hf c h ht hu hl hq mass (degree_le_radialDegree D d L S p))
    lower.andE₂.andE₁)

#print axioms subst_energy
#print axioms subst_divisor
#print axioms subst_matrix
#print axioms divisor_positive
#print axioms node_test

end LeanProofs.IPRA.Analysis.GaussianFillingNode
