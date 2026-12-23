import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionResidue

/-! # Evaluating a product remainder from the first column

A monic action on the power row determines multiplication after evaluation.
The input on the right supplies integral coefficients. Reading the output
directly from column zero avoids an extra integrality premise on the product. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalRightMapRank (subst_rightMap)
open GaussianResidueDot (powerAction apply_power_action)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open SpreadNeighborScalar (subst_residue)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2}
  {q F R S W m Z G H x X : PTm n}

def rowValue (q F R S W m G : PTm n) :=
  scalarPowerSum rowCoefficient q F R S W m (pairT q (pairT m G))

omit [Coefficients] in
ipra_subst rowValue [subst_scalarPowerSum,subst_pairT]

variable [ModularCoefficients]

theorem product_of_power_action (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length Z ≐ m)
    (shape : Γ ⊢[PRAAx] rowShape Z m zero) (hH : Γ ⊢[PRAAx] integerRows H m zero)
    (act : Γ ⊢[PRAAx] powerAction f q F R S W m m (action Z G m) x X) :
    Γ ⊢[PRAAx] rowValue q F R S W m (productRemainder Z G H m) ≐
      coeffMul q F R S X (rowValue q F R S W m H) := by
  unfold rowValue
  refine apply_power_action (B := action Z H m) (j := zero) (N := m) hq hF hm act ?_ ?_
  · unfold GaussianResidueDot.readsColumn
    ipra_enter [hi] with [hH] using [subst_action,subst_pairT,subst_integerRows]
    exact first_holds _ _ _ _ _ hH hi
  · ipra_enter [hi] with [hm,len,shape] using
      [subst_length,subst_rowShape,subst_pairT,subst_rightMap,subst_action,subst_productRemainder]
    have step := RationalSquareComposition.get (product _ (Syn.shift G) (Syn.shift H) _ hm len shape) hi hm
    unfold RationalSquareComposition.mul at step
    ipra_rw [← step,action_first _ _ _ _ hi,row_coefficient_at,row_residue_at]
      using [subst_residue]

#print axioms product_of_power_action

end LeanProofs.IPRA.Analysis.RationalMonicAction
