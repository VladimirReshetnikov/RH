import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRootFamily
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicPrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDyadicPooledGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeFloorRows

/-! # Choose the ratios, prices and inverse rows from the lift factors

The two ratios used by the mesh depend only on the factors and degree.
After computing the actual mesh, round the three inverse allowances
down. The single comparison includes all three rounding errors. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open RationalLogarithmRate (harmonicPrices harmonicPrices_under)
open RationalPrimeValuation (nonzero nonzero_right)
open RationalProductNormalization (rootT rootB root_ratios)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (Scale allIndices allIndices_of_indexed atIndex at_index indexed
  of_allIndices realAt row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateHeckeBudget (ResidualRows)

variable {Γ : List (Fm PTm 1)}

def priced (f : PTm 2) (e : PTm 1) (A : ZB) (S : Scale) (β J Y : PTm 1) : DyadicLift :=
  let a := rootT f e
  let b := rootB f e
  ⟨a,b,var 0,harmonicPrices a b S.K,A,
    ResidualRows.floors S.index (atIndex β) (atIndex J) (atIndex Y)⟩

def priceTest (F : DyadicLift) (z : SourceData) (S : Scale) (β J Y v : PTm 1) :=
  let n := atIndex (quo z.rank two)
  let r := auxiliaryRank cutoffCoordinate
  let H := ResidualRows.comparisonPrice S z.placeCount z.lifts z.base r β v
  allIndices z.lifts (ResidualRows.comparison S.index (atIndex β) (atIndex J) (atIndex Y)
    n (atIndex v) (realAt F.cost-ZT.ofNat S.index.K) (row (uniform F.rows one) one) H)

theorem priced_tests (f : PTm 2) (e : PTm 1) (A : ZB) (S : Scale) (β J Y : PTm 1)
    (z : SourceData) (v R : PTm 1) (he : Γ ⊢[PRAAx] le one e)
    (hd : Γ ⊢[PRAAx] le one S.K) (hT : Γ ⊢[PRAAx] le one (S.U*S.F)) :
    let F := priced f e A S β J Y
    (Γ ⊢[PRAAx] nonzero (F.raw R f z.lifts)) →
    (Γ ⊢[PRAAx] F.priceTest z S β J Y v) →
    (Γ ⊢[PRAAx] RationalProductNormalization.factorCaps f F.top F.bottom e z.lifts F.u ⋏
      F.prices z.lifts S.K ⋏ F.originalTests z S β J Y v) := by
  intro F live test
  have bounds := root_ratios f e z.lifts he (nonzero_right live)
  refine .andI bounds.andE₂ (.andI
    (harmonicPrices_under _ _ _ _ hd bounds.andE₁) (allIndices_of_indexed ?_))
  have pos : indexed Γ z.lifts ⊢[PRAAx] le one (S.index.U*S.index.F) := by
    have h := at_index z.lifts hT
    simp only [subst_le,one,PTm.subst_zero,PTm.subst_succ,PTm.subst_mul] at h
    exact h
  let n := atIndex (quo z.rank two)
  let h := ResidualRows.comparisonPrice S z.placeCount z.lifts z.base (auxiliaryRank cutoffCoordinate) β v
  let a := realAt F.cost - ZT.ofNat S.index.K - ZT.ofNat (atIndex v*S.index.K*atIndex zero)
  refine .andI (ResidualRows.floor_tests S.index _ _ _ n pos)
    (ResidualRows.floor_balance S.index (atIndex β) (atIndex J) (atIndex Y) n
      (atIndex v) a (row (uniform F.rows one) one) h pos ?_)
  have cmp := of_allIndices test
  dsimp only [a,n,h,ResidualRows.comparison] at cmp ⊢
  ipra_zle [atIndex,scalarAt,PTm.subst_zero] zsl cmp

#print axioms priced_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct.DyadicLift
