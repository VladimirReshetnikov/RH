import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMean
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftProjector
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # Line cuts from finite charts and an adjoint pair of counts

The metric hypothesis uses the two unscaled neighbor counts. The
incidence relation fixes the normalization of the backward operator.
The same data give both an orthogonal mean and the cut system for
any self-adjoint operator commuting with the forward action. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalDivision (reciprocal rationalEq_refl)
open RationalEqualizerTrace (cutSystem cutSystem_of_adjoint)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_mul_left scaleMat_congr_matEq)
open RationalMetricTraceInequalities (selfAdjoint scaledAdjoint orthProjector orthProjector_of_shift)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g r h D E : PTm 2} {p t i m x y z G A : PTm n}

def lineBalance (r h : PTm 2) (p t i m x z G : PTm n) :=
  matEq (matMul G (returnMatrix h p t i m z) m m m)
    (matMul (GaussianRationalRowIndependence.transpose (forwardMatrix r p t i m x) m m) G m m m) m m

ipra_subst lineBalance [subst_matEq,subst_matMul,subst_returnMatrix,subst_forwardMatrix,
  GaussianRationalRowIndependence.subst_transpose]

theorem lineReturn_adjoint (bal : Γ ⊢[PRAAx] lineBalance r h p t i m x z G) :
    Γ ⊢[PRAAx] scaledAdjoint G (forwardMatrix r p t i m x) (lineReturn h p t i m z)
      (reciprocal (natCode (pw p (monus t two)))) m :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) bal)

theorem lineMean_orthogonal (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (bal : Γ ⊢[PRAAx] lineBalance r h p t i m x z G) :
    Γ ⊢[PRAAx] orthProjector G (lineMean g p t m y) m :=
  orthProjector_of_shift gs gp (lineReturn_adjoint bal) (positive_natCode_of_pos (line_mass_pos hp.andE₁ ht))
    (lineMean_idempotent hp.andE₁ ht charts) (line_shift hp ht hi paths)

theorem line_cut_system (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (bal : Γ ⊢[PRAAx] lineBalance r h p t i m x z G)
    (ha : Γ ⊢[PRAAx] selfAdjoint G A m) (ta : Γ ⊢[PRAAx] RationalCyclicAction.commutes (forwardMatrix r p t i m x) A m) :
    Γ ⊢[PRAAx] cutSystem G A (forwardMatrix r p t i m x) (lineReturn h p t i m z)
      (lineMean g p t m y) (natCode (pred (pw p t))) m :=
  cutSystem_of_adjoint gs gp ha ta (lineReturn_adjoint bal) (positive_natCode_of_pos (line_mass_pos hp.andE₁ ht))
    (lineMean_idempotent hp.andE₁ ht charts) (line_shift hp ht hi paths)

#print axioms lineReturn_adjoint
#print axioms lineMean_orthogonal
#print axioms line_cut_system

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
