import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSubrangeMoment
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalRestrictedDensity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageMoment

/-! # Second moment for a restriction of the reference averages

Use the full conjugation correlation for the numerator. Only the
dimension calculation and the fraction retained depend on the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (subrange subrange_moment)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalEnergyComparison (restricted_margin)
open RationalProjectedEnergy.Regular (ambientBound)
open SpreadDualVolume (dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f W s M P b : PTm n}

theorem restricted_ambient (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (h : Γ ⊢[PRAAx] subrange averageCoeff P W s q p (dimension r k) f (averageData q p r k f))
    (hm : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode M) (density q p r k f)))
    (keep : let L := pw b (num 4)
      Γ ⊢[PRAAx] le ((L+num 3)*Simultaneous.total q p (dimension r k) f) (M*((L+num 3)+one)))
    (ref : let L := pw b (num 4)
      Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
        (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    Γ ⊢[PRAAx] ambientBound W (Simultaneous.total q p (dimension r k) f) s b
      (Simultaneous.args q p (dimension r k) f) :=
by
  apply restricted_margin hm rank _ ref keep
  exact rationalLE_congr (.eqRefl _) (multiply_congr (.eqRefl _) (averageCoeff_correlations f hq hp))
    (subrange_moment hq.andE₁ hp.andE₁ h)

#print axioms restricted_ambient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
