import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPointPresentation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSectionLookup

/-! # Trace comparison with all but one coordinate fixed

Use the ordinary trace of the simultaneous regular action on each
side. After reordering the indices, compare their difference with
a sum of traces at one inverse residue. The left and right copy
counts need not agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalProjectedEnergy.Regular
open RationalTensorPower (slotSection subst_slotSection)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2}
  {q p d f l s X Y j r t N x : PTm n}

def fixedTrace (q p d f l s X Y j r t v : PTm n) :=
  let M := Tuple.total q d one
  let b := pw M (monus f (succ j))*Tuple.total p d f
  shiftedTraceDifference q p d f l s X Y (leftSlotIndex q p d f (r*(M*b)+(v*b+t)))

ipra_subst fixedTrace [subst_shiftedTraceDifference,subst_leftSlotIndex,subst_ap2,PTm.subst_monus,Tuple.subst_total]

def fixedTraceMatch (F V H : PTm 2) (q p d f l s X Y j r t N x : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    rationalEq (fixedTrace (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift l) (Syn.shift s) (Syn.shift X) (Syn.shift Y) (Syn.shift j) (Syn.shift r)
      (Syn.shift t) (var 0))
      (pointSum F V H (Syn.shift q) (Syn.shift d) (tupleDual (Syn.shift q) (Syn.shift d) (var 0))
        (Syn.shift N) (Syn.shift x)))

ipra_subst fixedTraceMatch [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_rationalEq,
  subst_fixedTrace,subst_pointSum,subst_tupleDual]

theorem fixedTraceMatch_point (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (h : Γ ⊢[PRAAx] fixedTraceMatch F V H q p d f l s X Y j r t N x) :
    let M := Tuple.total q d one
    let a := pw M j
    let b := pw M (monus f (succ j))*Tuple.total p d f
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] pointMatch F V H q d N x (slotSection D one a M b r t) := by
  dsimp only [pointMatch]
  ipra_enter [hv] with [hq,hp,hj,hr,ht] using [subst_rationalEq,subst_cell,subst_pointSum,
    subst_tupleDual,subst_slotSection,subst_ap2,PTm.subst_monus,Tuple.subst_total,subst_leftSlotRows,subst_shiftedColumn]
  ipra_scope v _ _ shifting [l,s,X,Y]
  exact rationalEq_trans (shiftedSection_at l' s' X' Y' hq hp hj hr ht hv) (h.allOpen.wk.impE hv)

theorem fixedTraceMatch_presentation (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (v : Γ ⊢[PRAAx] residueList F V H q d N x)
    (h : Γ ⊢[PRAAx] fixedTraceMatch F V H q p d f l s X Y j r t N x) :
    let M := Tuple.total q d one
    let a := pw M j
    let b := pw M (monus f (succ j))*Tuple.total p d f
    let D := leftSlotRows q p d f (shiftedColumn q p d f l X) (shiftedColumn q p d f s Y) one
    Γ ⊢[PRAAx] pointPresentation F V H q d (slotSection D one a M b r t) :=
  pointPresentation_intro hf v (fixedTraceMatch_point hf.andE₁ hp hj hr ht h)

#print axioms fixedTraceMatch_point
#print axioms fixedTraceMatch_presentation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
