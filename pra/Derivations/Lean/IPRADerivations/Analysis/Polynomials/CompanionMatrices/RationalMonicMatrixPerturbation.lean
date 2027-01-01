import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnPerturbation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixBound

/-! # A reduced product with two inexact inputs

Reserve half the tolerance for reduction at the approximate root and
the other half for the errors of the matrix and column. All required
precisions are computed from coefficient lists and a radius. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual (close close_half_triangle
  perturbPrecision subst_perturbPrecision perturbPrecision_pos perturb_close)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramVariation (entriesClose)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalRightMapRank (rightMap)
open RationalConstantEvaluation (evaluated)
open RationalMonicEulerQuotient (original)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stepPrecision (A r k H m R D : PTm n) := perturbPrecision k (stepBound A r k H m R) (two*D)

ipra_subst stepPrecision [subst_perturbPrecision,subst_stepBound,two,one]

theorem stepPrecision_pos (A r k H m R D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (stepPrecision A r k H m R D) :=
  perturbPrecision_pos _ _ (Common.one_le_mul _ _ Common.one_le_two hd)

theorem perturbed_step (F m A r k H R z D U X B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] le (stepDemand F m A r k H R (two*D)) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U)
    (dy : Γ ⊢[PRAAx] entriesClose (matrixAt A r k m z) X r k one (stepPrecision A r k H m R D))
    (da : Γ ⊢[PRAAx] close (evaluated H k m z) B k zero zero one (stepPrecision A r k H m R D)) :
    Γ ⊢[PRAAx] close (evaluated (step F m A r k H) r m z) (rightMap X B r k one) r zero zero one D := by
  have h2 := Common.one_le_mul _ _ Common.one_le_two hd
  exact close_half_triangle hd (step_error F m A r k H R z (two*D) U hm h2 hu hz root)
    (perturb_close h2 (matrix_bound A r k H m R z hm hz) (column_bound A r k H m R z hm hz) dy da)

#print axioms subst_stepPrecision
#print axioms stepPrecision_pos
#print axioms perturbed_step

end LeanProofs.IPRA.Analysis.RationalMonicMatrixTerms
