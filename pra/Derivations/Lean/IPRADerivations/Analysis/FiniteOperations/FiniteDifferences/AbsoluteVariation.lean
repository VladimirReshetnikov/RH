import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteSignTest
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BoundedIndicatorVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ShiftedDifferences

/-! # Variation of an absolute value cutoff

Translate the zeroth differences of the table and its negative
by the same threshold. Each nonpositivity test has variation
at most d, so their conjunction has variation at most d+d. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector_congr zabs)
open GeneratedModels (of_derivation)
open ModelCompleteness (PRAModel)
open NaturalMinimum (choose)

def within (f : ZT 2) (t : PTm 1) : PTm 2 :=
  sign (affine f (ZT.ofNat one) (-ZT.ofNat t)) *
    sign (affine f (-ZT.ofNat one) (-ZT.ofNat t))

theorem within_at {Γ : List (Fm PTm 1)} (f : ZT 2) (t i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (within f t) i (var 0) ≐
      choose (zabs (entry f zero (pairT i (var 0)))) t := by
  simp only [within,SumTactics.inst2_mul,sign_at,inst2_selector]
  refine .eqTrans (congrMul (selector_congr ?_) (selector_congr ?_)) (absolute_test _ _)
  · ipra_zlc affine_zero f (ZT.ofNat one) (-ZT.ofNat t) i
  · ipra_zlc affine_zero f (-ZT.ofNat one) (-ZT.ofNat t) i

variable {M : PRAModel} {x : M.V} {f : ZT 2} {N d : PTm 1}

theorem differences.indicator (h : differences M x f d N) :
    boundedIndicator M x (sign f) N d := by
  refine ⟨?_,allowance f d,h.controls,of_derivation .nil (allowance_bound f d zero)⟩
  intro i _
  rw [sign_at,inst2_selector]
  exact of_derivation .nil (Common.eqb_le_one _ _)

theorem differences.within (h : differences M x f d N) (t : PTm 1) :
    boundedIndicator M x (RowVariation.within f t) N (d+d) :=
  (h.affine _ _).indicator.mul (h.affine _ _).indicator

#print axioms within_at
#print axioms differences.indicator
#print axioms differences.within

end LeanProofs.IPRA.Analysis.RowVariation
