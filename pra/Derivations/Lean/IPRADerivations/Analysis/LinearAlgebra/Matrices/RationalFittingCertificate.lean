import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFittingSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProperIdempotent

/-! # A characteristic projector from a singular polynomial value

The polynomial G may have arbitrary degree and rational coefficients.
If G(A) is singular but its m-th power survives, its stable image has
rank strictly between zero and m. The companion construction supplies
a polynomial certificate for that rank, without factorizing the
characteristic polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 22900

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCharacteristicVariation (coefficients coefficients_monic cayley_hamilton monicAnnihilator)
open RationalCyclicAction (power subst_power)
open RationalIdempotentBasis (rank subst_rank proper_rank)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSignedInteger (natCode)
open RationalStableProjector (fitting subst_fitting fitting_idempotent fitting_split_of_singular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m A : PTm n}

def fittingRank (A m : PTm n) := rank (fitting A m) m

def singularNonNilpotent (A m : PTm n) :=
  neg (nonzero (determinant A m)) ⋏ neg (matEq (power A m m) (zeroMat m m) m m)

ipra_subst fittingRank [subst_rank,subst_fitting]
ipra_subst singularNonNilpotent [subst_nonzero,subst_determinant,subst_matEq,subst_power,subst_zeroMat]

theorem singularNonNilpotent.bounds (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] singularNonNilpotent A m) :
    Γ ⊢[PRAAx] le one (fittingRank A m) ⋏ lt (fittingRank A m) m :=
  proper_rank (fitting_idempotent A m) (fitting_split_of_singular hm h.andE₁ h.andE₂)

private theorem fitting_scaled {P : PTm n} (e : Γ ⊢[PRAAx] matEq P (fitting A m) m m) :
    Γ ⊢[PRAAx] scaledProjector (natCode one) P m :=
  ipra_chain matEq_trans with matEq_symm [matEq_matMul e e,fitting_idempotent A m,← e,
    ← scaleMat_one P m m]

theorem fitting_projector_test (G : PTm 2) (A e z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    let H := scalarHorner G A m e z (succ e)
    Γ ⊢[PRAAx] projectorTest companionCoefficients A m (pred m)
      (fittingData coefficients G m (pairT A m) e z) (natCode one) (natCode (fittingRank H m)) := by
  have kill : Γ ⊢[PRAAx] monicAnnihilator coefficients A m m (pairT A m) :=
    .andI (coefficients_monic A m) (cayley_hamilton A m)
  exact .andI (le_of_lt (Common.pred_lt (Common.pos_of_one_le hm)))
    (.andI (fitting_scaled (fitting_polynomial_companion coefficients G (pairT A m) e z hm))
      ((matTrace_congr_matEq (fitting_polynomial G e z hm kill)).eqTrans
        (RationalIdempotentBasis.trace (fitting_idempotent _ _))))

#print axioms singularNonNilpotent.bounds
#print axioms fitting_projector_test

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
