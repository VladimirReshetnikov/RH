import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRationalPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCompactPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeScalarReduction
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogPriceCongruence

/-! # The original level comparisons imply the scalar tests

Pass to the ratio of coefficients and to the list of individual
determinant ratios. The original rational multiplier is retained.
Both the logarithmic price and every signed entry on the prime
columns are preserved. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs

open_ipra
open LeanProofs.IPRA.Analysis
open private lattice_of_eq from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalarPrices
open RationalDivision (subst_reciprocal)
open RationalWeightedLocal (subst_coefficients)
open SignedPrimeHeight (indexed balance_of_row_bound balancedBudget row Scale atIndex)
open TerminalCorrectedGram (Data)
open TerminalGainWeight (column)

variable {Γ : List (Fm PTm 1)} (d : CyclicInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N K : PTm 1)

def reduce : RationalInputs := ⟨d.X.reduce d.Y a.columnCount m,d.U.L.factor,d.U.u,d.F,d.H⟩

theorem rational_of_compact (h : Γ ⊢[PRAAx] d.compactTests b a G V q p m N) :
    Γ ⊢[PRAAx] (d.reduce a m).tests b a G V q p m N := by
  refine .andI h.andE₁ ?_
  dsimp only [RationalInputs.scalar,ScalarInputs.levelTests,SignedPrimeHeight.ScalarLevel.levels,reduce]
  ipra_enter [hi,hp]
  have t := (h.andE₂.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,read,slots⟩
  refine .andI (d.X.reduce_required d.Y hx hy)
    (.andI (.andI read.andE₁ ?_) (.andI ?_ slots.andE₂))
  · ipra_rw [d.X.reduce_volume d.Y hx hy same] using [subst_coefficients,subst_reciprocal]
    exact read.andE₂
  · have u := slots.andE₁
    refine .andI u.andE₁ (.andI u.andE₂.andE₁ (.andI u.andE₂.andE₂.andE₁ ?_))
    exact lattice_of_eq (d.X.reduce_scalar d.Y a.columnCount m) u.andE₂.andE₂.andE₂

theorem rational_of_geometry (hn : Γ ⊢[PRAAx] lt two N)
    (h : Γ ⊢[PRAAx] d.geometricTests b a G V q p m N) :
    Γ ⊢[PRAAx] (d.reduce a m).tests b a G V q p m N :=
  d.rational_of_compact b a G V q p m N
    (d.compact_of_direct b a G V q p m N (d.direct_of_geometry b a G V q p m N hn h))

theorem reduce_cost {Δ : List (Fm PTm 2)} :
    Δ ⊢[PRAAx] ZT.eq
      (((d.reduce a m).prices b a N K).cost.val (var 0) (var 1))
      ((d.compactInputs b a N K).cost.val (var 0) (var 1)) :=
  RationalFinitePart.product_cost _ _ d.U.u N K

theorem reduce_balance {s : Scale} {M L v : PTm 1} {C : ZB} {z H : ZT 1}
    (hw : s.w = column M L) (hn : s.N = atIndex N)
    (test : indexed Γ m ⊢[PRAAx] balancedBudget s z
      (row (d.compactInputs b a N K).rows one) C v H) :
    indexed Γ m ⊢[PRAAx] balancedBudget s z (row ((d.reduce a m).prices b a N K).rows one) C v H :=
  balance_of_row_bound hw hn (d.X.reduce_bound d.Y d.U a.columnCount m (a.degree*b.power N) N) test

#print axioms rational_of_compact
#print axioms rational_of_geometry
#print axioms reduce_cost
#print axioms reduce_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs
