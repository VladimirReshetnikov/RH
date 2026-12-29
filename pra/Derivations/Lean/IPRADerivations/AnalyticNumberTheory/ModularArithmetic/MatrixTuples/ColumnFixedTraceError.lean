import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPointError
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedTrace

/-! # Transfer a trace estimate to a fixed section

At a given column the comparison uses the actual trace difference
in simultaneous order. Rational equality of the two descriptions
suffices since subtraction normalizes both arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded subst_bounded)
open RationalDivision (subtract subst_subtract subtract_rationalEq_congr rationalEq_of_eq)
open RationalGaussianEmbedding (embed subst_embed)
open RationalProjectedEnergy.Regular
open RationalTensorPower (slotSection subst_slotSection)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f l s X Y j r t N x T v : PTm n}

def shiftedSection (q p d f l s X Y j r t : PTm n) :=
  let M := Tuple.total q d one
  let a := pw M j
  let b := pw M (monus f (succ j))*Tuple.total p d f
  let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
  slotSection D one a M b r t

ipra_subst shiftedSection [subst_slotSection,Tuple.subst_total,subst_leftSlotRows,
  subst_shiftedColumn,subst_ap2,PTm.subst_monus]

def fixedTraceError (F V H : PTm 2) (q p d f l s X Y j r t N x T : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    bounded (embed (subtract
      (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift l)
        (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (pointSum F V H (Syn.shift q) (Syn.shift d) (tupleDual (Syn.shift q) (Syn.shift d) (var 0))
        (Syn.shift N) (Syn.shift x)))) one (Syn.shift T))

ipra_subst fixedTraceError [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_bounded,
  subst_embed,subst_subtract,subst_fixedTrace,subst_pointSum,subst_tupleDual]

theorem shiftedSection_error (l s X Y Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hv : Γ ⊢[PRAAx] lt v (Tuple.total q d one)) :
    Γ ⊢[PRAAx] subtract (cell (shiftedSection q p d f l s X Y j r t) zero v) Z ≐
      subtract (fixedTrace q p d f l s X Y j r t v) Z :=
  subtract_rationalEq_congr (shiftedSection_at l s X Y hq hp hj hr ht hv)
    (rationalEq_of_eq (.eqRefl Z))

theorem fixedTraceError_point (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] fixedTraceError F V H q p d f l s X Y j r t N x T) :
    Γ ⊢[PRAAx] pointError F V H q d N x (shiftedSection q p d f l s X Y j r t) T := by
  unfold pointError
  ipra_enter [hv] with [hq,hp,hj,hr,ht] using [subst_bounded,subst_embed,subst_subtract,
    GaussianPolynomialDeterminantTerms.subst_cell,subst_shiftedSection,subst_pointSum,subst_tupleDual,
    Tuple.subst_total,subst_ap2,PTm.subst_monus]
  ipra_scope v _ _ shifting [l,s,X,Y,N,x,q,d]
  have e := shiftedSection_error l' s' X' Y' (pointSum F V H q' d' (tupleDual q' d' v) N' x')
    hq hp hj hr ht hv
  ipra_rw [e] using [subst_bounded,subst_embed]
  exact h.allOpen.wk.impE hv

#print axioms shiftedSection_error
#print axioms fixedTraceError_point

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
