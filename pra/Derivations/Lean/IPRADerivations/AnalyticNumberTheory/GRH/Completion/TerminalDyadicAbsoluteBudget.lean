import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicRootPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeAbsolutePrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeRootRoom

/-! # One finite sum and the individual absolute logarithms

Compute the finite contribution before varying the lift index.
Nonvanishing of the original product gives positivity of the
absolute value in each logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalFiniteProduct (subst_product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalProductValues (nonzero_factor)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale allIndices allIndices_of_indexed atIndex atIndexZ at_index
  index_lt indexed of_allIndices row total total_uniform_index)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (arch subst_arch)
open TerminalRateHeckeBudget.ResidualRows (absoluteBudget comparison_of_absolute)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (S : Scale) (P β J Y v : PTm 1)
  (f : PTm 2) (A : ZB)

def absoluteTest :=
  let y := inst2 f (fstT (var 0 : PTm 1)) (sndT (var 0))
  let W := atIndex (arch (S.U*S.F) z.placeCount z.lifts z.base)
  let n := atIndex (quo z.rank two)
  let r := atIndex (auxiliaryRank cutoffCoordinate)
  allIndices z.lifts (absoluteBudget S.index (atIndex P) (atIndex β) (atIndex J)
    (atIndex Y) n (atIndex v) r W y (atIndexZ (total S A)))

private theorem positive {t : PTm 1} (h : Γ ⊢[PRAAx] le one t) :
    indexed Γ z.lifts ⊢[PRAAx] le one (atIndex t) := by
  have g := at_index z.lifts h
  simp only [subst_le,one,PTm.subst_zero,PTm.subst_succ] at g
  exact g

theorem price_of_absolute (e : PTm 1) (power : S.c = e*P)
    (he : Γ ⊢[PRAAx] le one e) (hd : Γ ⊢[PRAAx] le one S.K) (hv : Γ ⊢[PRAAx] le one v)
    (room : Γ ⊢[PRAAx] le (S.U*S.F*(num 8+num 3*(two*quo z.rank two)))
      (arch (S.U*S.F) z.placeCount z.lifts z.base))
    (live : Γ ⊢[PRAAx] nonzero (RationalFiniteProduct.product f z.lifts (var 0)))
    (paid : Γ ⊢[PRAAx] absoluteTest z S P β J Y v f A) :
    Γ ⊢[PRAAx] (priced f e A S β J Y).priceTest z S β J Y v := by
  have cap := at_index z.lifts room
  have nz := at_index z.lifts live
  rw [subst_nonzero,subst_product,Syn.subst_var] at nz
  have hy := nonzero_factor nz (index_lt z.lifts)
  let W := arch (atIndex (S.U*S.F)) (atIndex z.placeCount) (atIndex z.lifts) (atIndex z.base)
  have hp : S.index.c = atIndex e*atIndex P := by
    simp only [Scale.index,power,atIndex,scalarAt,PTm.subst_mul]
  refine allIndices_of_indexed (comparison_of_absolute S.index (atIndex P) (atIndex β)
    (atIndex J) (atIndex Y) (atIndex (quo z.rank two)) (atIndex v)
    (atIndex (auxiliaryRank cutoffCoordinate)) W f e S.K (row (uniform A one) one)
    rfl hp (positive z hd) (positive z he) (positive z hv) ?_ hy ?_)
  · simp only [W,Scale.index,atIndex,scalarAt,PTm.subst_mul]
    simp only [subst_le,subst_arch,PTm.subst_mul,PTm.subst_add,two,one,
      PTm.subst_zero,PTm.subst_succ,PTm.subst_num] at cap
    exact cap
  have pay := of_allIndices paid
  have width : atIndex (arch (S.U*S.F) z.placeCount z.lifts z.base) = W := by
    simp only [W,atIndex,scalarAt,subst_arch]
  rw [width] at pay
  ipra_zle [absoluteBudget,ZT.toZ_eq (total_uniform_index S A)] zsl pay

#print axioms price_of_absolute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
