import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeneratedBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRoundedCosets

/-! # The ordinary reference projection with a computed width

Apply the rounding bound at the actual query parameters. The number
of copies, coset prefix, basis and normalized compression are terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.GaussianMatrixEnergy (columnGram subst_columnGram)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedClasses (prefixTest)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadSplit.Bessel (roundedGroups sourceCopies cosetData rounded_cosets)

private theorem query_gram {n : ℕ} {Γ : List (Fm PTm n)} {q p d f W s a k : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ dimension a k)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p (dimension a k) f) s) :
    Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s := by
  ipra_rw [hd] using [subst_columnGram,Simultaneous.subst_total]
  exact gram

def cosetTest := prefixTest (Simultaneous.Samples.relation SpreadSplit.Bessel.Rows.keep)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

def selectedGroups :=
  let e := querySpan r u.data.projection.span
  roundedGroups e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)
    e.f (sourcePeriod r r.tailOrder)

def selectedCopies :=
  let e := querySpan r u.data.projection.span
  sourceCopies e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)
    e.f (sourcePeriod r r.tailOrder)

def selectedData :=
  let e := querySpan r u.data.projection.span
  cosetData e.q e.p (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)
    e.f (u.selectedGroups r)

theorem query_cosets (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let v := u.fromCosets r (u.selectedGroups r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (u.selectedCopies r) ⋏
      (v.s ≐ sourcePeriod r r.tailOrder * u.selectedCopies r) ⋏
      selectedAverageTests r v.data cosetTest (u.selectedData r) (v.generated r).W v.s := by
  intro v
  let e := querySpan r u.data.projection.span
  let a := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have fields := bessel_fields r u.data false hN
  have pos : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (sourcePeriod r r.tailOrder) :=
    pw_one_le (Common.one_le_succ _) _
  have cut := rounded_cosets fields.andE₁ fields.andE₂.andE₁ (width_of_supply r r.tailOrder)
    (middle_positive r r.tailOrder) (query_place_positive r hN) pos (query_coset_room r u.data hN)
  refine .andI cut.andE₁ (.andI cut.andE₂.andE₁ ?_)
  refine selectedAverageTests_congr_basis (u.generated_coset r (u.selectedGroups r)) ?_
  exact .andI (query_gram (q := e.q) (p := e.p) (d := e.d) (a := a) (k := k) (f := e.f)
    (add_comm k (two*a+one)) cut.andE₂.andE₂.andE₁) cut.andE₂.andE₂.andE₂

#print axioms query_cosets

end GaussianWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
