import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelContainment
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Passing a discriminant bound to a lattice containing the level kernel

The target basis need not be the output of the row algorithm. It
suffices to express the computed columns integrally in that basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalLevelBasis (basis)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F W S T L P b p q r M t d : PTm n}

theorem regular_coordinates
    (inv : Γ ⊢[PRAAx] matEq (matMul L F p b p) (identityMat p) p p)
    (ns : Γ ⊢[PRAAx] nonzero (determinant S p))
    (eq : Γ ⊢[PRAAx] matEq (matMul F S b p p) (matMul W T b p p) b p) :
    Γ ⊢[PRAAx] nonzero (determinant T p) := by
  have h := matEq_trans (matMul_assoc L W T p b p p)
    (matEq_trans (matMul_congr_right _ p b p (matEq_symm eq))
      (matEq_trans (matEq_symm (matMul_assoc L F S p b p p))
        (matEq_trans (matMul_congr_left _ p p p inv) (matMul_id_left S p p))))
  have left := matEq_trans (matMul_assoc (ratInv S p) _ T p p p p)
    (matEq_trans (matMul_congr_right _ p p p h) (ratInv_mul_left S p ns))
  exact nonzero_det_of_left_inverse _ T p left

theorem level_lattice (H : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le q r)
    (ip : Γ ⊢[PRAAx] integerRect P q p)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F p b p) (identityMat p) p p)
    (it : Γ ⊢[PRAAx] integerMatrix T p)
    (eq : Γ ⊢[PRAAx] matEq (matMul F (basis P p q M) b p p) (matMul W T b p p) b p)
    (base : Γ ⊢[PRAAx] le (pw t two*magnitude (disc H F b p))
      (pw d two*denominatorOf (disc H F b p))) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (disc H W b p))
      (pw (pw M r*d) two*denominatorOf (disc H W b p)) := by
  ipra_rcases RationalLevelBasis.index ip hm hq as ⟨is,ns,cap⟩
  exact level_containment H F W _ T b p t d _ eq it (regular_coordinates inv ns eq) is cap base

#print axioms level_lattice

end LeanProofs.IPRA.Analysis.RationalCommonIndex
