import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceKernel

/-! # The signed trace column as a difference of action traces

Hold the other coordinates fixed and vary just the marked slot.
The same action program works for either regular multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 26600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open RationalDivision (subtract_congr)
open RationalMatrixAlgebra (matMul_congr)
open RationalMatrixAverages (traceColumn traceColumn_at traceGap subst_traceGap)
open RationalMatrixTraceAndProjectors (matTrace_congr matSub_at)
open RationalProjectedEnergy.Regular (shiftedTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f l s X Y j r t i : PTm n}

def slotActions : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  fixedAction (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e)
    (fstT (sndT e)) (var 0)

theorem slotActions_at (q p d f j r t l i : PTm n) :
    Γ ⊢[PRAAx] inst2 slotActions i (slotArgs q p d f j r t l zero) ≐
      fixedAction q p d f j r t l i := by
  ipra_eval! [slotActions,slotArgs,subst_fixedAction]

def slotTraceGap (q p d f l s X Y j r t : PTm n) :=
  let N := Simultaneous.total q p d f
  traceGap slotActions slotActions (Tuple.total q d one) (slotArgs q p d f j r t l zero)
    (slotArgs q p d f j r t s zero) (l*N) (s*N) X Y

ipra_subst slotTraceGap [subst_traceGap,subst_slotArgs,Tuple.subst_total,Simultaneous.subst_total]

theorem slotTraceColumn_at (p f l X j r t : PTm n) (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] cell (traceColumn slotActions (Tuple.total q d one) X (l*N)
      (slotArgs q p d f j r t l zero)) i zero ≐ shiftedTrace q p d f l X (fixedIndex q p d f j r t i) := by
  intro N
  refine (traceColumn_at _ _ _ _ hi).eqTrans ?_
  exact matTrace_congr (matMul_congr (slotActions_at _ _ _ _ _ _ _ _ _) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)) (.eqRefl _)

theorem slotTraceGap_at (p f l s X Y j r t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] cell (slotTraceGap q p d f l s X Y j r t) i zero ≐
      fixedTrace q p d f l s X Y j r t i :=
  (matSub_at _ _ _ _ _ _ hi (le_refl one)).eqTrans
    (subtract_congr (slotTraceColumn_at p f l X j r t hi) (slotTraceColumn_at p f s Y j r t hi))

#print axioms slotActions_at
#print axioms slotTraceColumn_at
#print axioms slotTraceGap_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
