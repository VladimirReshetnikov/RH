import IPRADerivations.Algebra.FiniteSeries.ScalarPowerAffine
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineResidue
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicResidueProduct

/-! # Evaluation of affine rational coefficient rows -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed subst_embed scalarOne)
open SpreadNeighborIntegralResidue (holds subst_holds)
open TerminalVacuumCyclotomicAffineRows (affineRows subst_affineRows)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q m G H A a : PTm n}

theorem affine_value (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (scale : Γ ⊢[PRAAx] holds (embed A) q a) :
    Γ ⊢[PRAAx] rowValue q F R S W m (affineRows G H A m) ≐
      coeffAdd q F (rowValue q F R S W m G) (coeffScale q F a (rowValue q F R S W m H)) := by
  unfold rowValue
  refine scalar_power_affine _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,g,h,scale] using
    [subst_pairT,subst_affineRows,subst_integerRows,subst_holds,subst_embed]
  exact affine_coefficient hq hi g h scale

theorem add_value (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] rowValue q F R S W m (affineRows G H scalarOne m) ≐
      coeffAdd q F (rowValue q F R S W m G) (rowValue q F R S W m H) :=
  (affine_value F R S W hq g h (natural_scalar_holds one hq)).eqTrans
    (sum_congr _ _ (.eqRefl _) (scalar_power_normal _ _ _ _ _ _ _ hq))

theorem subtract_multiple_value (F R S W d : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] rowValue q F R S W m (affineRows G H (RationalArithmetic.negative (fraction d one)) m) ≐
      coeffAdd q F (rowValue q F R S W m G)
        (coeffScale q F (pred q*d) (rowValue q F R S W m H)) :=
  affine_value F R S W hq g h (negative_scalar_holds d hq)

#print axioms affine_value
#print axioms add_value
#print axioms subtract_multiple_value

end LeanProofs.IPRA.Analysis.RationalMonicAction
