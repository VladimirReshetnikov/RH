import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRestriction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarCorrection

/-! # Transport the correction blocks to the actual scalar restrictions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalKroneckerProduct (matKron_id)
namespace OrbitMap

variable {K H I F p b h : PTm n}

open GaussianRationalRowIndependence (transpose)
variable {G J A X : PTm n}

theorem transport_corner
    (act : Γ ⊢[PRAAx] projectedAction K H I F p b h)
    (ok : Γ ⊢[PRAAx] respectsRect H F X p p h) :
    Γ ⊢[PRAAx] respectsRect (headScalar K p b h) (footScalar K p b h) X p p h :=
  respectsRect_change ok (matEq_symm (headScalar_eq act)) (matEq_symm (footScalar_eq act))

theorem projected_correction
    (act : Γ ⊢[PRAAx] projectedAction K (adjointTable F J p h) I F p b h)
    (inv : Γ ⊢[PRAAx] matEq (matMul J J h h h) (identityMat h) h h)
    (form : Γ ⊢[PRAAx] balanced I J A b h)
    (sum : Γ ⊢[PRAAx] matEq (matAdd (transpose A b b) A b b) G b b)
    (col : Γ ⊢[PRAAx] respectsRect I F X b p h) :
    Γ ⊢[PRAAx] correctionAction (headScalar K p b h) I (footScalar K p b h) G A X p b h := by
  have blocks := correction_of_column inv (table_dual F J p h) form sum col
  have same := matEq_refl (Γ := Γ) I b (b*h)
  exact .andI (respectsRect_change blocks.andE₁ (matEq_symm (headScalar_eq act)) same)
    (.andI (transport_corner act blocks.andE₂.andE₁)
      (respectsRect_change col same (matEq_symm (footScalar_eq act))))

#print axioms transport_corner
#print axioms projected_correction

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
