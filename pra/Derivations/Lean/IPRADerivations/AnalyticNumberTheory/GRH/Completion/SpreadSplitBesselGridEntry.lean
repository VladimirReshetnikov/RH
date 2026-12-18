import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetWidth
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseLabels

/-! # The density times the two phases as one repeated grid entry

The upper part of each retained row has a tail and a field coordinate.
Removing those two coordinates from the density leaves precisely the
multiplicity of the repeated grid. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell)
open ModularArithmetic.ColumnFrames (tuple_order)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCenteredFrame (repeatedGrid)
open SpreadDualVolume (dimension upper)
open SpreadSingular (field)
open Rows (Labels tails_mul)
open Rows.Labels (repeats)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p r k f mq mp nq np u v a b c d X Y : PTm n}

theorem grid_entry
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hmq : Γ ⊢[PRAAx] lt mq (Tuple.total q k f)) (hmp : Γ ⊢[PRAAx] lt mp (Tuple.total p k f))
    (hnq : Γ ⊢[PRAAx] lt nq (Tuple.total q k f)) (hnp : Γ ⊢[PRAAx] lt np (Tuple.total p k f))
    (hu : Γ ⊢[PRAAx] lt u (repeats q p r k f)) (hv : Γ ⊢[PRAAx] lt v (repeats q p r k f))
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b p)
    (hc : Γ ⊢[PRAAx] lt c q) (hd : Γ ⊢[PRAAx] lt d p)
    (first : Γ ⊢[PRAAx] gridAxis q X mq nq a c)
    (second : Γ ⊢[PRAAx] gridAxis p Y mp np b d) :
    let R := repeats q p r k f
    let Mp := Tuple.total p k f
    Γ ⊢[PRAAx] rationalEq
      (multiply (density q p r k f) (multiply X Y))
      (cell (repeatedGrid q p R (middleOrder q p k f)) ((mq*Mp+mp)*(R*(q*p))+(u*(q*p)+(a*p+b)))
        ((nq*Mp+np)*(R*(q*p))+(v*(q*p)+(c*p+d)))) := by
  intro R Mp
  let h := upper r k*f
  have order : Γ ⊢[PRAAx] Tuple.total q k f*Mp ≐ middleOrder q p k f :=
    congrMul (tuple_order f hq.andE₂.andE₂ hk) (tuple_order f hp.andE₂.andE₂ hk)
  have hi := lt_congr (.eqRefl _) order (Order.mul_add_lt_mul hmq hmp)
  have hj := lt_congr (.eqRefl _) order (Order.mul_add_lt_mul hnq hnp)
  have count : Γ ⊢[PRAAx] pw q h*pw p h ≐ R*(q*p) :=
    (congrMul (tails_mul q k hr hf) (tails_mul p k hr hf)).eqSymm.eqTrans
      (by unfold R repeats; ipra_ring)
  exact grid_read hq.andE₁ hp.andE₁ count hi hj hmp hnp hu hv ha hb hc hd first second

theorem grid_label {y z : Labels n}
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hy : Labels.Valid Γ q p r k f y) (hz : Labels.Valid Γ q p r k f z)
    (first : Γ ⊢[PRAAx] gridAxis q X y.i z.i y.a z.a)
    (second : Γ ⊢[PRAAx] gridAxis p Y y.j z.j y.b z.b) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (density q p r k f) (multiply X Y))
      (cell (repeatedGrid q p (repeats q p r k f) (middleOrder q p k f))
        (y.index q p r k f) (z.index q p r k f)) :=
  grid_entry hq hp hr hk hf hy.hi hy.hj hz.hi hz.hj
    (Order.mul_add_lt_mul hy.hu hy.hv) (Order.mul_add_lt_mul hz.hu hz.hv)
    hy.ha hy.hb hz.ha hz.hb first second

#print axioms grid_entry
#print axioms grid_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
