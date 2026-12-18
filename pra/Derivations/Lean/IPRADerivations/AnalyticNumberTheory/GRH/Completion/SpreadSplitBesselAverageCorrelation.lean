import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProductRatio
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularProductCorrelation

/-! # Correlation of the rational unipotent projector coefficient

The factor (density)² comes from the two reads of the coefficient.
Both remaining factors are the reference sums over the corresponding
survivor lists. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Dilation (key subst_key)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianRealPart (realBody)
open RationalSignedPairing (correlations)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field groupProduct groupFactor subst_groupFactor correlations_groupProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f : PTm n}

theorem reference_read (q r k f i : PTm n) :
    Γ ⊢[PRAAx] inst2 (realBody normalizedPhase) i (key q r k f zero) ≐
      fstT (rationalAt q r k f i) := by
  simp only [realBody,inst2,subst_fstT]
  exact congrFst (rational_at _ _ _ _ _ _)

theorem averageCoeff_product (q p r k f : PTm n) :
    Γ ⊢[PRAAx] groupProduct averageCoeff (realBody normalizedPhase) (realBody normalizedPhase)
      q p (dimension r k) f (density q p r k f) (averageData q p r k f)
      (key q r k f zero) (key p r k f zero) := by
  unfold groupProduct
  ipra_enter [_hi] using [Simultaneous.subst_total,subst_groupFactor,subst_key,subst_dimension,
    subst_density,subst_averageData,subst_inst2,subst_multiply]
  exact (averageCoeff_at _ _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _)
    (multiply_congr (reference_read _ _ _ _ _).eqSymm (reference_read _ _ _ _ _).eqSymm))

theorem averageCoeff_correlations (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k)) :
    let N := Simultaneous.total q p (dimension r k) f
    let u := Simultaneous.args q p (dimension r k) f
    Γ ⊢[PRAAx] correlations Simultaneous.conjugation averageCoeff N N u (averageData q p r k f) ≐
      multiply (multiply (density q p r k f) (density q p r k f)) (referenceProduct q p r k f zero zero) :=
  correlations_groupProduct hq hp (averageCoeff_product q p r k f)

#print axioms averageCoeff_product
#print axioms averageCoeff_correlations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
