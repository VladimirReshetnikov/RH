import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAmbientMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightMoment
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageCorrelation

/-! # The full second moment for the two reference averages

A column isometry onto the specified range fixes the density via
its dimension. The product correlation bound then gives the full
moment without a further estimate on translations. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (permutation total_pos)
open GaussianMatrixEnergy (columnGram rightRange_dimension rightRange_moment secondMoment
  compressions orbitArgs)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE transitive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl multiply_rationalEq_congr)
open RationalEnergyComparison (density_bound)
open RationalProjectedEnergy.Regular (pointAction ambientBound)
open SpreadDualVolume (dimension)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f W s L b : PTm n}

theorem average_width (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f) :
    let N := Simultaneous.total q p (dimension r k) f
    Γ ⊢[PRAAx] rationalEq (natCode s) (multiply (natCode N) (density q p r k f)) :=
  rationalEq_trans (rightRange_dimension hq.andE₁ hp.andE₁ h gram)
    (rationalEq_of_eq (multiply_rationalEq_congr (rationalEq_refl _) (averageCoeff_zero f hq hp)))

theorem average_moment (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f)
    (ref : Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
      (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    let N := Simultaneous.total q p (dimension r k) f
    let T := compressions (pointAction (permutation true))
    let z := orbitArgs q p (dimension r k) f W s
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (secondMoment T s N z))
      (natCode ((L+num 3)*s*s)) := by
  intro N T z
  have eq := (rightRange_moment hq.andE₁ hp.andE₁ h).eqTrans
    (multiply_congr (.eqRefl _) (averageCoeff_correlations f hq hp))
  exact density_bound (total_pos _ _ hq.andE₁ hp.andE₁) (average_width hq hp gram h) eq ref

theorem average_ambient (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension r k) f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f)
    (ref : let L := pw b (num 4)
      Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
        (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    Γ ⊢[PRAAx] ambientBound W (Simultaneous.total q p (dimension r k) f) s b
      (Simultaneous.args q p (dimension r k) f) :=
  transitive (average_moment hq hp gram h ref)
    (natCode_order _ _ (mul_le_mul_right _ (mul_le_mul_right _ (by ipra_le!))))

#print axioms average_width
#print axioms average_moment
#print axioms average_ambient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
