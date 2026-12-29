import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerStabilization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphScalar

/-! # The canonical projector onto the stable image

The image of A^m and its kernel are complementary in dimension m.
Apply a section of A^(2m) between two copies of A^m. The resulting
projector respects intertwiners even though the section was selected
using the standard metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalStableProjector

open_ipra


open GaussianRationalRowIndependence (transpose)
open RationalCyclicAction
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image sectionMap)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B Y m : PTm n}

def inner (H m : PTm n) := sectionMap (identityMat m) (matMul H H m m m) m m
def fitting (A m : PTm n) := projector (power A m m) (inner (power A m m) m) m

ipra_subst inner [sectionMap,RationalIndependentColumns.selectedRank,
  RationalIndependentColumns.subst_columnSelector,RationalIndependentColumns.subst_reader,
  RationalOrthogonalBasis.subst_absorbRank,subst_identityMat,subst_matMul]
ipra_subst fitting [subst_power,subst_inner,subst_projector]

theorem fitting_stable (A m : PTm n) :
    let H := power A m m
    Γ ⊢[PRAAx] stable H (inner H m) m := by
  intro H
  obtain ⟨R,right⟩ := power_right (Γ := Γ) A m
  obtain ⟨L,left⟩ := power_right (Γ := Γ) (transpose A m m) m
  have t := transpose_power A m m (Γ := Γ)
  have l := left_square_of_transpose (R := L) (H := H) (m := m) (matEq_trans t
    (matEq_trans left (matMul_congr_left L m m m (matEq_matMul (matEq_symm t) (matEq_symm t)))))
  let Q := matMul H H m m m
  have h := (image Q m (Γ := Γ) (sym m) (pivots m)).andE₂
  exact stable_of_factors right l (matEq_trans (matMul_congr_left Q m m m h.andE₁) h.andE₂)

theorem fitting_fixes (A m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (fitting A m) (power A m m) m m m) (power A m m) m m :=
  fixes_right (fitting_stable A m)

theorem fitting_idempotent (A m : PTm n) :
    Γ ⊢[PRAAx] idempotent (fitting A m) m :=
  idempotent_of_stable (fitting_stable A m)

theorem fitting_intertwine
    (e : Γ ⊢[PRAAx] matEq (matMul Y A m m m) (matMul B Y m m m) m m) :
    Γ ⊢[PRAAx] matEq (matMul Y (fitting A m) m m m) (matMul (fitting B m) Y m m m) m m :=
  intertwine (fitting_stable A m) (fitting_stable B m)
    (matEq_symm (power_intertwine m (matEq_symm e)))

theorem fitting_commutes (e : Γ ⊢[PRAAx] commutes Y A m) :
    Γ ⊢[PRAAx] commutes Y (fitting A m) m :=
  fitting_intertwine e

open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_iff_comm_blockBasis)
open RationalMetricGraph (scalar_commute)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg subst_blockMetric)

theorem fitting_block {E a h : PTm n} (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a m m h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (fitting A (m*h)) := by
  apply (isBlockAlgMat_iff_comm_blockBasis _ _ _ _ _ _ alg).iffMpr
  ipra_enter [hi] with [alg,ha] using [subst_isCommRatAlg,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_fitting,subst_blockMetric,subst_entry]
  exact flip (fitting_commutes (flip (scalar_commute alg ha hi)))

#print axioms fitting_stable
#print axioms fitting_fixes
#print axioms fitting_idempotent
#print axioms fitting_intertwine
#print axioms fitting_commutes
#print axioms fitting_block

end LeanProofs.IPRA.Analysis.RationalStableProjector
