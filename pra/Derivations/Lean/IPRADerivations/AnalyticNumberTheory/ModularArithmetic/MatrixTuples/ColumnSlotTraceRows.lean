import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotTraceGap
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedTraceError

/-! # Moving from a marked trace column to a tensor section

The two representations of the trace difference agree entrywise
after transposition. Rational equality suffices for row membership. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalProjectedEnergy.Regular (shiftedSection_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f l s X Y j r t i : PTm n}

theorem shiftedSection_eq_traceGap (l s X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f)) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] matEq (shiftedSection q p d f l s X Y j r t)
      (transpose (slotTraceGap q p d f l s X Y j r t) M one) one M := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hu,hv] with [hq,hp,hj,hr,ht] using [subst_shiftedSection,subst_slotTraceGap,
    subst_rationalEq,subst_cell,subst_transpose,Tuple.subst_total,subst_ap2,PTm.subst_monus]
  ipra_rw [Order.eq_zero_of_lt_one hu] using [subst_rationalEq,subst_cell]
  ipra_scope [_, v] _ _ shifting [l,s,X,Y,p,f,j,r,t]
  refine rationalEq_trans (shiftedSection_at l' s' X' Y' hq hp hj hr ht hv) (rationalEq_of_eq ?_)
  exact ((transpose_lookup _ _ _ _ _ (le_refl one) hv).eqTrans
    (slotTraceGap_at p' f' l' s' X' Y' j' r' t' hv)).eqSymm

#print axioms shiftedSection_eq_traceGap

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
