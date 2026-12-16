import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdaptedCut

/-! # Cost of a level change followed by a kernel cut

The adapted columns still span the restricted family integrally.
Use the determinant cap before adaptation. The widths are equal in
the object theory, even though they are different terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalCommonIndex (regular_coordinates level_containment)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc subst_disc)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H L F W Q S b p s t d g : PTm n}

theorem adapted_cost
    (inv : Γ ⊢[PRAAx] matEq (matMul L F p b p) (identityMat p) p p)
    (is : Γ ⊢[PRAAx] integerMatrix S p) (ns : Γ ⊢[PRAAx] nonzero (determinant S p))
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant S p)) g)
    (size : Γ ⊢[PRAAx] p ≐ s) (iq : Γ ⊢[PRAAx] integerRect Q s p)
    (eq : Γ ⊢[PRAAx] matEq (matMul W Q b s p) (matMul F S b p p) b p)
    (base : Γ ⊢[PRAAx] le (pw t two*magnitude (disc H F b p))
      (pw d two*denominatorOf (disc H F b p))) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (disc H W b s))
      (pw (g*d) two*denominatorOf (disc H W b s)) := by
  ipra_rw [← size] at iq using [subst_integerRect]
  ipra_rw [← size] at eq using [subst_matEq,subst_matMul]
  ipra_rw [← size] using [subst_magnitude,subst_denominatorOf,subst_disc]
  have change := matEq_symm eq
  exact level_containment H F W S Q b p t d g change iq (regular_coordinates inv ns change)
    is cap base

theorem after_change (inv : Γ ⊢[PRAAx] matEq (matMul L F p b p) (identityMat p) p p)
    (ns : Γ ⊢[PRAAx] nonzero (determinant S p)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (ratInv S p) L p p b) (matMul F S b p p) p b p)
      (identityMat p) p p := by
  have read := matEq_trans (matEq_symm (matMul_assoc L F S p b p p))
    (matEq_trans (matMul_congr_left S p p p inv) (matMul_id_left S p p))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ p p p read) (ratInv_mul_left S p ns))

#print axioms adapted_cost
#print axioms after_change

end LeanProofs.IPRA.Analysis.PairedDiscriminants
