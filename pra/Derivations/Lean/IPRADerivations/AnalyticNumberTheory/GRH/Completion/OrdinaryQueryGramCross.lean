import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalValueClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearingPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedGram

/-! # A scalar ceiling test for the Gram factor

At the computed frame price the signed floor already pays the reserve
in the Gram estimate. The remaining logarithmic bound follows from one
cross multiplication, either on a raw fraction or on a rational code. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor_bounds)
open LeanProofs.IPRA.IntOrder (zabs)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalGramLogBound (blockPrice)
open RationalLogarithmRate (bottom top under under_normalize under_of_ceiling)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueClearing (fraction)
open TerminalDeterminantProduct (columnNumerator columnWeight)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def NormPair.gramCross (A B : PTm 1) :=
  let D := (w.factors.scale q).K
  let a := w.framePrice q - ZT.ofNat one
  le (A * bottom D a) (top D a * B)

theorem NormPair.estimate_of_gram_rate (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (rate : Γ ⊢[PRAAx] under (zabs (numeratorOf w.gram)) (denominatorOf w.gram)
      (w.factors.scale q).K (w.framePrice q)) :
    Γ ⊢[PRAAx] w.gramEstimate q (w.framePrice q) := by
  let s := q.movingInputs
  let c := w.factors.price q
  let W := columnWeight s c.horizon
  let N := columnNumerator s (movingOrder q.tailOrder) (w.factors.precision q)
    (fieldDiscriminant s) c.mesh c.horizon
  have hw := (w.gram_scales q guard).andE₂
  refine .andI rate ?_
  ipra_zle [NormPair.framePrice, blockPrice, NormPair.gramExtras]
    𝔞 (w.degree*w.rank)*zsl (zfloor_bounds N W hw).andE₁

/-- A raw numerator and denominator can be tested before normalization. -/
theorem estimate_of_fraction_cross {r v e A B y : PTm 1}
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (test : Γ ⊢[PRAAx] (clearingPair q r v e (fraction A B) y).gramCross q A B) :
    let u := clearingPair q r v e (fraction A B) y
    Γ ⊢[PRAAx] u.gramEstimate q (u.framePrice q) := by
  intro u
  exact u.estimate_of_gram_rate q guard (under_normalize (under_of_ceiling A B _
    (u.framePrice q) (u.gram_scales q guard).andE₁ (.andI ha hb) test))

/-- The same test works for a nonzero rational code of either sign. -/
theorem NormPair.estimate_of_gram_cross (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (nz : Γ ⊢[PRAAx] nonzero w.gram)
    (test : Γ ⊢[PRAAx] w.gramCross q (zabs (numeratorOf w.gram)) (denominatorOf w.gram)) :
    Γ ⊢[PRAAx] w.gramEstimate q (w.framePrice q) :=
  w.estimate_of_gram_rate q guard (under_of_ceiling _ _ _ (w.framePrice q)
    (w.gram_scales q guard).andE₁ (.andI nz (denominator_positive w.gram)) test)

#print axioms NormPair.estimate_of_gram_rate
#print axioms estimate_of_fraction_cross
#print axioms NormPair.estimate_of_gram_cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
