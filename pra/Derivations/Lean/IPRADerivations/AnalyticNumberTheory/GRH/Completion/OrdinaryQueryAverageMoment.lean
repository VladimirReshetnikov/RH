import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAverageKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReferenceRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageMoment

/-! # Fourth-power moment estimate at the ordinary query

The two tests on W determine the entire moment. The supplied
prime windows already meet the required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (columnGram subst_columnGram)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalProjectedEnergy.Regular (ambientBound subst_ambientBound)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field)
open SpreadSplit.Bessel (averageRange average_ambient referenceProduct)
open TerminalJoinNearBound (base)

private theorem transport {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W s r k b : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ dimension r k)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (h : Γ ⊢[PRAAx] averageRange W s q p r k f)
    (ref : let L := pw b (num 4)
      Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
        (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    Γ ⊢[PRAAx] ambientBound W (Simultaneous.total q p d f) s b (Simultaneous.args q p d f) := by
  ipra_rw [hd] at gram using [subst_columnGram,Simultaneous.subst_total]
  ipra_rw [hd] using [subst_ambientBound,Simultaneous.subst_total,Simultaneous.subst_args]
  exact average_ambient hq hp gram h ref

theorem moment_of_average (r : Request) (w : RegularWitness) (W s : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] averageTests r w W s) :
    let e := querySpan r w.projection.span
    let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] ambientBound W e.N s b e.args := by
  intro e b
  let a := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have fields := bessel_fields r w false hN
  exact transport (q := e.q) (p := e.p) (d := e.d) (r := a) (k := k) (f := e.f)
    (W := W) (s := s) (b := b) (add_comm k (two*a+one))
    fields.andE₁ fields.andE₂.andE₁ h.andE₁ h.andE₂ (reference_ratio r w zero zero hN)

#print axioms moment_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
