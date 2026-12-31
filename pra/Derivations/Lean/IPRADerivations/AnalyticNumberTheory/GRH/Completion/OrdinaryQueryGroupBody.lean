import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftClass

/-! # Reading the assigned two-prime row under a finite sum

The varying input of the binary program is the group index. All
field, slot and rank parameters come from the original generator. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (twoPrimeArgs subst_twoPrimeArgs)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (code left right subst_code subst_left subst_right)
open ModularArithmetic.ColumnFrames (tupleLift subst_tupleLift)
open ModularArithmetic.Jacobi (normSlots)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (atLevel)

def groupBody (x : PTm 1) : PTm 2 :=
  let s := fun v => inst1 v (var 1 : PTm 2)
  let T := atLevel (inst1 rankRequest.movingInputs.twist x) (inst1 cutoffCoordinate x)
  let p := s (inst1 first x)
  let q := s (inst1 second x)
  let m := s (inst1 width x)
  let f := s (inst1 places x)
  let v := code p q m f (var 0)
  let lift := fun r => tupleLift normSlots r (s T.E) (s T.C) m (s (degree x)) f
  twoPrimeArgs (s (dimension x)) p q
    (lift p (s (inst1 (input first) x)) (left q m f v))
    (lift q (s (inst1 (input second) x)) (right q m f v))

theorem groupBody_at (x i : PTm 1) :
    inst2 (groupBody x) i (var 0) = groupRow x i := by
  change Syn.subst ![i,var 0] (groupBody x) = _
  simp only [groupBody,subst_twoPrimeArgs,subst_tupleLift,subst_code,subst_left,subst_right,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]
  rfl

#print axioms groupBody_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.PrincipalSlots
