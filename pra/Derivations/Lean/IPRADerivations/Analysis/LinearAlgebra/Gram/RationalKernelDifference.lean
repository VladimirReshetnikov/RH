import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingGenerators

/-! # Divisibility of the pairing difference on constrained columns

Pull the two forms back to the original lift coordinates. The
difference equals J − J K modulo the left and right constraints.
On integral lifts the correction vanishes and I − K supplies M. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalKernelGram (kernel_pairing)
open RationalLocalInversion (scaleMat)
open RationalLocalQuotient (quotient global_pairing)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalMetricPairing (pairing pairing_subtract)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V J K N W R S P Q X Y L T Z a b r s m M : PTm n}

def differenceIdentity (G H U V P Q J K R S L T a b r s : PTm n) :=
  matEq (pairingDifference G H U V P Q b a)
    (matAdd (matSub J (matMul J K a a a) a a)
      (matAdd (matMul (transpose R r a) L a r a) (matMul T S a s a) a a) a a) a a

theorem on_lifts (J K N W a m : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (matSub J (matMul J K a a a) a a) N W a m)
      (liftDifference J K N W a m) m m := by
  let D := transpose N a m
  refine matEq_trans (pairing_subtract J _ N W a m) (matSub_congr_matEq (matEq_refl _ m m) ?_)
  exact matEq_trans (matMul_congr_left W m a m (matEq_symm (matMul_assoc D J K m a a a)))
    (matMul_assoc _ K W m a a m)

theorem kernel_quotient
    (hm : Γ ⊢[PRAAx] le one M)
    (ij : Γ ⊢[PRAAx] integerRect J a a)
    (iz : Γ ⊢[PRAAx] integerRect Z a a)
    (cong : Γ ⊢[PRAAx] matEq (identityMat a) (matAdd K (scaleMat (natCode M) Z a a) a a) a a)
    (inn : Γ ⊢[PRAAx] integerRect N a m)
    (rn : Γ ⊢[PRAAx] matEq (matMul R N r a m) (zeroMat r m) r m)
    (px : Γ ⊢[PRAAx] matEq (matMul P N b a m) X b m)
    (iw : Γ ⊢[PRAAx] integerRect W a m)
    (sw : Γ ⊢[PRAAx] matEq (matMul S W s a m) (zeroMat s m) s m)
    (qy : Γ ⊢[PRAAx] matEq (matMul Q W b a m) Y b m)
    (eq : Γ ⊢[PRAAx] differenceIdentity G H U V P Q J K R S L T a b r s) :
    Γ ⊢[PRAAx] integerMatrix (quotient M (pairingDifference G H U V X Y b m) m) m := by
  have link := kernel_pairing rn sw eq
  have img := restrict_columns G H U V P Q N W X Y b a m px qy
  exact global_pairing hm ij inn iz iw cong (matEq_trans (matEq_symm (on_lifts J K N W a m))
    (matEq_trans (matEq_symm link) img))

#print axioms kernel_quotient

end LeanProofs.IPRA.Analysis.PairedDiscriminants
