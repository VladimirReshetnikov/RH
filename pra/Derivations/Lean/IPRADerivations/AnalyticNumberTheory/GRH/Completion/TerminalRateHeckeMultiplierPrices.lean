import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeLiftPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftFactors

/-! # Direct logarithm of the lift multiplier

Read the local pairings at two, which is in every chart.
This gives the archimedean price without an additional estimate
on the operator norm. A finite representative
for each factor preserves every tested valuation and supplies the
integral tail. The signed comparison charges its actual logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open RationalFinitePart (family finiteRow)
open RationalProductValues (regular)
open RationalLogarithmRate (factorRow scalarFactors)
open TerminalCorrectedGram (Data)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

theorem TerminalLocalHeight.Chart.includes_two (z : Chart) (o : SourceData) :
    Γ ⊢[PRAAx] lt two (z.extent o) := by
  have den := RationalNormalForm.denominator_positive (Γ := Γ) z.q
  ipra_le! with [den] using [Chart.extent,TerminalSourceCredit.count,TerminalNewtonSource.extra]

namespace TerminalRateHeckeBudget.CyclicInputs

variable (d : CyclicInputs) (b : LocalField) (a : Data 1) (G V : PTm 2) (q p m N K : PTm 1)

def multiplierInputs : PriceInputs :=
  d.withLiftCost b a N (factorRow d.U.L.factor d.U.u K)

theorem tests_multiplier (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.tests b a G V q p m N (d.multiplierInputs b a N K).rows :=
  d.U.charged_of_raw d.X d.Y (d.U.rawLevels_exact d.X d.Y (a.degree*b.power N) h)

theorem log_multiplier (hd : Γ ⊢[PRAAx] le one K) (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] scalarFactors d.U.L.factor (d.multiplierInputs b a N K).cost m d.U.u K (var 0) :=
  d.U.scalarFactors_of_levelData d.X d.Y hd hn h

def finiteInputs : PriceInputs := d.withLiftCost b a N (finiteRow d.U.L.factor d.U.u N K)

theorem tests_finite (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.tests b a G V q p m N (d.finiteInputs b a N K).rows :=
  d.U.charged_of_raw d.X d.Y (d.U.rawLevels_exact d.X d.Y (a.degree*b.power N) h)

theorem regular_factors (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] regular d.U.L.factor m d.U.u :=
  d.U.regular_of_levelData d.X d.Y hn h

theorem log_finite (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.U.L.factor) (d.finiteInputs b a N K).cost m
      (pairT N d.U.u) K (var 0) :=
  RationalFinitePart.factors _ _ _ _ _ hd

#print axioms regular_factors
#print axioms tests_finite
#print axioms log_finite
#print axioms tests_multiplier
#print axioms log_multiplier
#print axioms TerminalLocalHeight.Chart.includes_two

end TerminalRateHeckeBudget.CyclicInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
