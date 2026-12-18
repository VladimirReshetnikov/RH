import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeDeterminantPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCompactCharges

/-! # Price the Hecke steps before choosing their starting forms

The volume and scalar tests depend only on the step operators and
scalars. The normalized determinants give the same charge in every
choice of starting forms, so the identity forms supply the diagrams. -/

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

def canonical : CyclicInputs := { d with X := d.X.canonical, Y := d.Y.canonical }

def compactInputs : PriceInputs :=
  let r := d.U.compactRows d.X d.Y (a.degree*b.power N)
  { d.finiteInputs b a N K with charges := r, rows := r }

theorem compact_canonical :
    d.canonical.compactInputs b a N K = d.compactInputs b a N K := rfl

def compactTests :=
  let D := a.degree
  let ref := constant (divide (d.X.scalar m) (d.Y.scalar m)) (b.size D)
  regular d.U.L.factor m d.U.u ⋏
  d.X.basicLevels d.Y a.columnCount m N
    (b.reads D G V ⋏ (d.monic b a N).volumeTest b a m)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

theorem compact_of_direct (h : Γ ⊢[PRAAx] d.directTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.compactTests b a G V q p m N :=
  .andI h.andE₁ (d.X.basic_of_direct d.Y h.andE₂)

theorem tests_compact (h : Γ ⊢[PRAAx] d.compactTests b a G V q p m N) :
    Γ ⊢[PRAAx] d.canonical.tests b a G V q p m N (d.compactInputs b a N K).rows :=
  d.U.charged_of_compact d.X.canonical d.Y.canonical (a.degree*b.power N)
    (d.X.direct_canonical d.Y h.andE₂)

theorem log_compact (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.U.L.factor) (d.compactInputs b a N K).cost m
      (pairT N d.U.u) K (var 0) :=
  d.log_finite b a m N K hd

theorem compact_le {R : ZB} (h : Γ ⊢[PRAAx] d.tests b a G V q p m N R) :
    Γ ⊢[PRAAx] rowBound (d.compactInputs b a N K).rows R m N :=
  d.U.compact_rows_le d.X d.Y h

theorem compact_balance {s : Scale} {M L v : PTm 1} {C : ZB} {z H : ZT 1}
    (hw : s.w = column M L) (hn : s.N = atIndex N)
    (h : Γ ⊢[PRAAx] d.directTests b a G V q p m N)
    (test : indexed Γ m ⊢[PRAAx] balancedBudget s z
      (row (d.determinantInputs b a N K).rows one) C v H) :
    indexed Γ m ⊢[PRAAx] balancedBudget s z (row (d.compactInputs b a N K).rows one) C v H :=
  balance_of_row_bound hw hn
    (d.compact_le b a G V q p m N K (d.tests_determinant b a G V q p m N K h)) test

#print axioms compact_canonical
#print axioms compact_of_direct
#print axioms tests_compact
#print axioms log_compact
#print axioms compact_le
#print axioms compact_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs
