import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCountedWeights

/-! # A trace criterion using one signed weight per deep code

The hypotheses refer only to the canonical lifts. To build the
trace certificate, remove the uncovered classes and take the new
ordinary weights at least conjugates. A finite error allowance
pays for removing these classes on both sides of the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 28300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (deepSize subst_deepSize deepLifts deepArgs splitIntegrals smallOutside
  codedChanges countedWeights indicatorArgs orbitWeight standardWeights standardArgs
  pieceModulus_ge_two orbitWeight_central signatureWeight)
open RationalGaussianEmbedding (scalarOne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W : PTm 2}
  {q p d f l s X Y j r t a L x w T : PTm n}

def atomPrecision (q a d L T : PTm n) :=
  succ (deepSize q a d) * comparisonPrecision q a d L T

ipra_subst atomPrecision [subst_deepSize,subst_comparisonPrecision]

theorem atomPrecision_pos (q a d L : PTm n) (ht : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le one (atomPrecision q a d L T) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) (le_trans
    (Common.one_le_two_mul _ (Common.one_le_two_mul _ ht)) (comparisonPrecision_ge q a d L T))

def atomMasses (F G B W : PTm 2) : PTm 2 :=
  massEntries (unitDensity (signatureWeight (orbitWeight
    (standardWeights deepLifts (countedWeights F G B W))))) (splitTerms G B)

theorem traceApproximation_of_atoms (hf : Γ ⊢[PRAAx] field q d)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B q a d L x)
    (coarse : Γ ⊢[PRAAx] coarseComparison deepLifts W q p d f l s X Y j r t
      (deepSize q a d) (deepArgs q a d) w (two*(two*traceScale q p d f l s X Y j r t)))
    (cells : Γ ⊢[PRAAx] latticeComparison F G B deepLifts W q a d L x
      (deepSize q a d) (deepArgs q a d) w (comparisonPrecision q a d L (traceScale q p d f l s X Y j r t)))
    (small : Γ ⊢[PRAAx] smallOutside F G B W q a d L x w
      (atomPrecision q a d L (traceScale q p d f l s X Y j r t))) :
    Γ ⊢[PRAAx] traceApproximation F residueProgram (atomMasses F G B W) q p d f l s X Y j r t := by
  have hp := hf.andE₂.andE₂
  have ht := traceScale_pos (Γ := Γ) q p d f l s X Y j r t
  have hu := Common.one_le_two_mul _ ht
  have hv := le_trans hu (cellPrecision_ge q a d L _)
  have changes := codedChanges.changes hp (smallOutside.changes hp (atomPrecision_pos q a d L ht) tab small)
  have first := coarseComparison.replace hp hu (comparisonPrecision_ge q a d L _) coarse changes
  have second := latticeComparison.replace hp hv cells changes
  have e := sampleErrors.of_comparisons hp ht first second
  let V := countedWeights F G B W
  let z := standardArgs q a d (deepSize q a d) (deepArgs q a d) (indicatorArgs q a d L x w)
  exact traceApproximation_of_weighted (D := orbitWeight (standardWeights deepLifts V))
    (C := scalarOne) (u := PackedRectangle.orbitArgs (PackedRectangle.pieceModulus q a) d z)
    hf tab (countedWeights.support W w hp tab)
    (orbitWeight_central (standardWeights deepLifts V) d z (pieceModulus_ge_two a hp)) e

#print axioms atomPrecision_pos
#print axioms traceApproximation_of_atoms

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
