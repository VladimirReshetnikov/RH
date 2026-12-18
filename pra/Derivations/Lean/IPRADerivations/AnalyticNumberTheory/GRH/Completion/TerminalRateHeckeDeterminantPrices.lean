import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMultiplierPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeRowBound

/-! # Exact prices for the two level determinants

Use the same rational correction and the actual local determinants.
The two diagram regularity tests replace the Gram, partner and
projection data. Geometric certificates still imply these tests
and bound the resulting row on every fixed harmonic column. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDivision (divide)
open RationalFinitePart (family)
open RationalLogarithmRate (scalarFactors)
open RationalMonicConstant (constant)
open RationalProductValues (regular)
open SignedPrimeHeight (rowBound indexed balance_of_row_bound balancedBudget row Scale atIndex)
open TerminalCorrectedGram (Data)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} (d : CyclicInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N K : PTm 1)

def determinantInputs : PriceInputs :=
  { d.finiteInputs b a N K with rows := d.U.determinantRows d.X d.Y (a.degree*b.power N) }

def directTests :=
  let D := a.degree
  let ref := constant (divide (d.X.scalar m) (d.Y.scalar m)) (b.size D)
  regular d.U.L.factor m d.U.u ⋏
  d.X.directLevels d.Y a.columnCount m N
    (b.reads D G V ⋏ (d.monic b a N).volumeTest b a m)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

theorem direct_of_geometry (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.directTests b a G V q p m N :=
  .andI (d.regular_factors b a G V q p m N hn h)
    (d.U.direct_of_charged d.X d.Y (d.tests_finite b a G V q p m N one h))

theorem tests_determinant (h : Γ ⊢[PRAAx] d.directTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.tests b a G V q p m N (d.determinantInputs b a N K).rows :=
  d.U.charged_of_direct d.X d.Y (a.degree*b.power N) h.andE₂

theorem log_determinant (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.U.L.factor) (d.determinantInputs b a N K).cost m
      (pairT N d.U.u) K (var 0) :=
  d.log_finite b a m N K hd

theorem determinant_le {R : ZB} (h : Γ ⊢[PRAAx] d.tests b a G V q p m N R) :
    Γ ⊢[PRAAx] rowBound (d.determinantInputs b a N K).rows R m N :=
  d.U.determinant_rows_le d.X d.Y h

theorem balance_of_geometry {s : Scale} {M L v : PTm 1} {C : ZB} {z H : ZT 1}
    (hw : s.w = column M L) (hn : s.N = atIndex N)
    (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N)
    (test : indexed Γ m ⊢[PRAAx] balancedBudget s z
      (row (d.finiteInputs b a N K).rows one) C v H) :
    indexed Γ m ⊢[PRAAx] balancedBudget s z (row (d.determinantInputs b a N K).rows one) C v H :=
  balance_of_row_bound hw hn
    (d.determinant_le b a G V q p m N K (d.tests_finite b a G V q p m N K h)) test

#print axioms direct_of_geometry
#print axioms tests_determinant
#print axioms log_determinant
#print axioms determinant_le
#print axioms balance_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs
