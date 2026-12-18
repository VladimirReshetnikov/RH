import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselCount
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Foundations.PowerStaircaseShift

/-! # The index of the retained ranks

For d = k+2r+1 the first k factors p^j−1 cancel against the middle
group. The triangular exponents differ by the free upper dimension
plus k. This gives an exact integer multiplier, without division. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase odd_shift subst_staircase)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q r k : PTm n}

namespace ModularArithmetic.ColumnFrames

/-- The product of p^j−1 over k < j ≤ k+h. -/
def reducedTail (p k h : PTm n) := ap2 (prodF (offB factors)) h (pairT k p)

ipra_subst reducedTail [subst_ap2]

theorem reduced_add (p k h : PTm n) :
    Γ ⊢[PRAAx] reduced p (k+h) ≐ reduced p k * reducedTail p k h :=
  prod_split_at factors k h p

theorem tupleOrder_shift (p k r f : PTm n) :
    Γ ⊢[PRAAx] tupleOrder p (k+(two*r+one)) f ≐ tupleOrder p k f *
      pw (pw p ((k+r)*(two*r+one)) * reducedTail p k (two*r+one)) f := by
  unfold tupleOrder
  ipra_rw [odd_shift,reduced_add]
  ipra_pow_eq

end ModularArithmetic.ColumnFrames

namespace GRH.SpreadSplit.Bessel.Rows

open ModularArithmetic.ColumnFrames (tupleOrder tuple_order tupleOrder_shift subst_tupleOrder
  reducedTail subst_reducedTail)
open SpreadDualVolume (dimension upper)
open SpreadSingular (field)

def indexFactor (p r k f : PTm n) := pw (pw p k * reducedTail p k (two*r+one)) f

ipra_subst indexFactor [subst_reducedTail,pw,subst_ap2]

theorem order_factor (p r k f : PTm n) :
    Γ ⊢[PRAAx] tupleOrder p (dimension r k) f ≐
      tupleOrder p k f * pw p (upper r k*f) * indexFactor p r k f := by
  unfold dimension
  ipra_rw [add_comm (two*r+one) k,tupleOrder_shift] using [subst_tupleOrder]
  unfold indexFactor upper
  ipra_pow_eq

theorem size_factor (f : PTm n) (h : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] Tuple.total p (dimension r k) f ≐ size p r k f * indexFactor p r k f := by
  have hp := h.andE₂.andE₂
  refine (tuple_order f hp h.andE₂.andE₁).eqTrans ((order_factor _ _ _ _).eqTrans ?_)
  exact congrMul ((congrMul (tuple_order _ hp hk).eqSymm (.eqRefl _)).eqTrans
    (size_eq f h hk).eqSymm) (.eqRefl _)

theorem length_factor (f : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] Simultaneous.total q p (dimension r k) f ≐
      size q r k f * size p r k f * (indexFactor q r k f * indexFactor p r k f) := by
  refine (Simultaneous.total_product _ _ hq.andE₁ hp.andE₁).eqTrans
    ((congrMul (size_factor f hq hk) (size_factor f hp hk)).eqTrans ?_)
  ipra_ring

#print axioms size_factor
#print axioms length_factor

end GRH.SpreadSplit.Bessel.Rows

end LeanProofs.IPRA.AnalyticNumberTheory
