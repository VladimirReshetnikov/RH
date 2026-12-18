import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramAuxiliaryMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedEstimates

/-! # Read both positive radii from the fixed reference table

The selected Gram determinant and the largest auxiliary squared length
give a pair of positive fractions. Their sizes still enter the product
test. Neither positivity nor the two Gram bounds need further input. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (referenceAt)
open TerminalRateAccount (Radii)
open TerminalRowGramPivotOrder (determinantValue)

variable {Γ : List (Fm PTm 1)}

namespace TerminalRateAccount.Radii

open RationalPositiveCover (top bottom)

variable (w : PTm 2) (A b N r x : PTm 1)

def forMatrix : Radii :=
  let L := determinantValue w A b r x
  let M := RowGramAuxiliaryMaximum.maximum w A b N r x
  ⟨top L, bottom L, top M, bottom M⟩

theorem matrix_positive : Γ ⊢[PRAAx] (forMatrix w A b N r x).positive := by
  have h := RationalPositiveCover.positive (Γ := Γ) (determinantValue w A b r x)
  exact .andI h.andE₁ (.andI h.andE₂
    (RationalPositiveCover.positive (RowGramAuxiliaryMaximum.maximum w A b N r x)))

theorem matrix_side :
    let c := forMatrix w A b N r x
    Γ ⊢[PRAAx] TerminalGramCompletion.side w A b N r x c.selected c.short :=
  RowGramAuxiliaryMaximum.computed w A b N r x

end TerminalRateAccount.Radii

namespace SpreadRamifiedIndex.RegularWitness

variable (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def computedRadii :=
  let a := w.linearBasis S t D
  let e := a.frame
  let r := a.selectedRank S t D
  Radii.forMatrix one (referenceAt e.trace e.cut r zero zero)
    (e.trace.rows*e.trace.classes) e.trace.columns r zero

theorem computed_positive : Γ ⊢[PRAAx] (w.computedRadii S t D).positive :=
  Radii.matrix_positive _ _ _ _ _ _

theorem computed_side : Γ ⊢[PRAAx] w.fixedSide S t D (w.computedRadii S t D) := by
  let a := w.linearBasis S t D
  let e := a.frame
  let r := a.selectedRank S t D
  exact Radii.matrix_side one (referenceAt e.trace e.cut r zero zero)
    (e.trace.rows*e.trace.classes) e.trace.columns r zero

theorem fixed_of_computed
    (rank : Γ ⊢[PRAAx] w.linearRank S t D)
    (price : Γ ⊢[PRAAx] w.fixedProduct S t D (w.computedRadii S t D)) :
    Γ ⊢[PRAAx] w.fixedEstimates S t D (w.computedRadii S t D) :=
  .andI (w.computed_positive S t D) (.andI rank (.andI (w.computed_side S t D) price))

#print axioms computed_positive
#print axioms computed_side
#print axioms fixed_of_computed

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
