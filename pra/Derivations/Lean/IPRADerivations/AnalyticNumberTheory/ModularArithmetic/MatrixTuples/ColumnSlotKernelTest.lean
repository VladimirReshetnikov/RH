import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotTraceRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalKernel

/-! # A single exact comparison for a marked section

Compute a shared column of coefficients from the signed trace gap.
Compare the traces of the two products with the corresponding
weighted actions. No expansion of the signed trace is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalArgmin (rationalEq subst_rationalEq)
open RationalInnerInverse (inRows rows_of_factor)
open RationalMatrixAlgebra (matEq_trans)
open RationalMatrixAverages (weightedProductTrace subst_weightedProductTrace traceGap_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f l s X Y j r t i : PTm n}

def slotComparison (q p d f l s X Y j r t : PTm n) :=
  let M := Tuple.total q d one
  let N := Simultaneous.total q p d f
  let W := radicalTest q d (slotTraceGap q p d f l s X Y j r t)
  rationalEq
    (weightedProductTrace slotActions M W (slotArgs q p d f j r t l zero) (l*N) X)
    (weightedProductTrace slotActions M W (slotArgs q p d f j r t s zero) (s*N) Y)

ipra_subst slotComparison [subst_rationalEq,subst_weightedProductTrace,subst_slotArgs,
  subst_radicalTest,subst_slotTraceGap,Tuple.subst_total,Simultaneous.subst_total]

theorem slotComparison_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (e : Γ ⊢[PRAAx] slotComparison q p d f l s X Y j r t) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shiftedSection q p d f l s X Y j r t) M M one := by
  let M := Tuple.total q d one
  let N := Simultaneous.total q p d f
  have gap := traceGap_rows (R := radicalGram q d) (d := M) (N := M)
    (U := slotActions) (V := slotActions) (u := slotArgs q p d f j r t l zero)
    (v := slotArgs q p d f j r t s zero) (a := l*N) (b := s*N) (X := X) (Y := Y) e
  exact rows_of_factor (matEq_trans (shiftedSection_eq_traceGap l s X Y hq hp hj hr ht) gap)

#print axioms slotComparison_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
