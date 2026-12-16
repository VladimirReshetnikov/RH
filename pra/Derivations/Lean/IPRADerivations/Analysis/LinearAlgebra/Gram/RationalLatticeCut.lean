import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestFamilyBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelIndex

/-! # Discriminant estimates from lattice coordinates

Compare two changes of the common basis, test the exceptional
columns against forms vanishing on that basis and bound the cost
of the change of level on the full family. The integer matrix of
exceptional pairings uses the columns before orthogonal projection. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockLeftInverse (prefix_inverse)
open RationalBlockTriangular (zeroMat)
open RationalCommonIndex (common_index level_index)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalKernelProduct (levelRestriction restriction_bound)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalResidualBlock (residual_integer_pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ T M N f F W A B E R V S P Q U q : PTm n}

theorem lattice_estimates (c : Cut n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hd : Γ ⊢[PRAAx] le one c.minor) (hi : Γ ⊢[PRAAx] le one c.index)
    (scale : Γ ⊢[PRAAx] T ≐ c.index*c.weight)
    (inv : Γ ⊢[PRAAx] matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
      (identityMat (c.width+m)) (c.width+m) (c.width+m))
    (fx : Γ ⊢[PRAAx] matEq c.common (matMul F B b c.p c.p) b c.p)
    (fw : Γ ⊢[PRAAx] matEq W (matMul F A b c.p c.p) b c.p)
    (ia : Γ ⊢[PRAAx] integerMatrix A c.p)
    (ib : Γ ⊢[PRAAx] integerMatrix B c.p)
    (idx : Γ ⊢[PRAAx] magnitude (determinant A c.p) ≐ I)
    (low : Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b c.p)) (magnitude (disc H W b c.p)))
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose E b c.q) H c.q b b)
      c.common c.q b c.p) (zeroMat c.q c.p) c.q c.p)
    (ir : Γ ⊢[PRAAx] integerMatrix R c.q)
    (nr : Γ ⊢[PRAAx] nonzero (determinant R c.q))
    (pair : Γ ⊢[PRAAx] matEq (pairing H E c.extra b c.q) R c.q c.q)
    (hn : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] testFamily (metricGram H E b c.q) c.q N f c.term c.minor)
    (level : Γ ⊢[PRAAx] matEq (c.basis b m) (matMul V S b (c.width+m) (c.width+m)) b (c.width+m))
    (hm : Γ ⊢[PRAAx] le one M)
    (rows : Γ ⊢[PRAAx] levelRestriction M S (c.width+m) (two*c.rank*f) P Q U q)
    (base : Γ ⊢[PRAAx] le (pw (τ*c.index) two*magnitude (disc H V b (c.width+m)))
      (pw c.minor two*denominatorOf (disc H V b (c.width+m)))) :
    Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f one := by
  have headInv := prefix_inverse (c.head b) c.last c.inverse b c.width m inv
  have firstInv := prefix_inverse c.common c.extra _ b c.p c.q headInv
  have left := matEq_trans (matMul_assoc _ F B c.p b c.p c.p)
    (matEq_trans (matMul_congr_right _ c.p b c.p (matEq_symm fx)) firstInv)
  have nz := nonzero_det_of_left_inverse _ B c.p left
  have common := common_index H F c.common W A B b c.p I D fx fw ia ib nz idx low
  have r := residual_integer_pairing H E c.common c.extra R b c.p c.q orth ir nr pair
  have mid := minor_bound H E (c.middle H b) b c.q (c.maximum N f) c.minor
    hb sh ph r.andE₁ r.andE₂ hd (test_cap hn hd tests)
  ipra_rcases restriction_bound hm rows as ⟨is,cost⟩
  have full := level_index H V (c.basis b m) S b (c.width+m) (τ*c.index) c.minor
    (pw M (two*c.rank*f)) level is cost base
  exact .andI hd (.andI hi (.andI scale (.andI inv (.andI common (.andI mid full)))))

#print axioms lattice_estimates

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
