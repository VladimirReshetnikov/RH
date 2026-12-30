import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCoarseMaskRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedTrace

/-! # Equations for the filtered coarse sums

The right hand side stores the signed fixed traces. The left
hand matrix tests the same listed residues at each dual tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 24100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (massData subst_massData)
open GaussianPolynomialDeterminantTerms (cell)
open RationalFiberSum (maskMatrix subst_maskMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d i : PTm n}

def coarseConstraints (G : PTm 2) (q a d h L y N : PTm n) :=
  maskMatrix (coarseRow G) (Tuple.total q d one) N (massData q a d h L y)

def traceColumnArgs (q p d f l s X Y j r t : PTm n) :=
  pairT (pairT (pairT q p) (pairT d f))
    (pairT (pairT (pairT l s) (pairT X Y)) (pairT j (pairT r t)))

private def traceColumnEntry : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := fstT (fstT (sndT (var 2)))
  let e := sndT (fstT (sndT (var 2)))
  let v := sndT (sndT (var 2))
  fixedTrace (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (sndT e)
    (fstT v) (fstT (sndT v)) (sndT (sndT v)) (var 0)

def fixedTraceColumn (q p d f l s X Y j r t : PTm n) :=
  Foundations.Table.table traceColumnEntry (Tuple.total q d one) one (traceColumnArgs q p d f l s X Y j r t)

ipra_subst coarseConstraints [subst_maskMatrix,Tuple.subst_total,subst_massData]
ipra_subst traceColumnArgs [subst_pairT]
ipra_subst fixedTraceColumn [Foundations.Table.subst_table,Tuple.subst_total,subst_traceColumnArgs]

theorem fixedTraceColumn_at (p f l s X Y j r t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] cell (fixedTraceColumn q p d f l s X Y j r t) i zero ≐
      fixedTrace q p d f l s X Y j r t i := by
  ipra_table hi (le_refl one) [fixedTraceColumn,traceColumnEntry,traceColumnArgs,subst_fixedTrace]

#print axioms fixedTraceColumn_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
