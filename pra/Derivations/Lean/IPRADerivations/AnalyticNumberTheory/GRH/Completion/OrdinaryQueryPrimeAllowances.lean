import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySplitEstimates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeUnitRow
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTwoAllowances

/-! # Pay the unit contribution at the actual prime mesh

The unit row vanishes beyond the far cutoff. Its weighted total gives
the exact second allowance when the scale is divisible by the far
factorial. Only the projection row needs a separate global estimate.
At each prime the sum of the two allowances must still cover the
valuation deficit of the original product. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open Primes (prime)
open Products (fact)
open SignedPrimeHeight (Scale total twoAllowances two_allowances)
open TerminalDeterminantProduct (DyadicLift primeMajorant prime_majorant_iff thresholdRow)
open TerminalGainWeight (column)
open TerminalRateHeckeBudget (unitRow unit_total)
open TerminalRateHeckeBudget.ResidualRows (finiteEstimate)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (X : ZB) (l : PTm 1)

def projectionTest :=
  let S := w.factors.scale q
  zle (ZT.ofNat S.U*total S X) (ZT.ofNat (S.c*w.upperBudget q))

def allowances :=
  let z := principalData q q.tailOrder (w.factors.precision q)
  twoAllowances X (unitRow z) (w.dimension*(auxiliaryRank cutoffCoordinate+z.rank))
    (w.dimension*z.rank*l)

def localTest (p : PTm 1) :=
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let A := DyadicLift.priced F.lift F.degree (w.allowances q X l) (F.scale q)
    (F.beta q) (F.jet q) (F.units q)
  A.localBound z F.power (F.copies q) one w.rank F.shape F.gram F.lift
    (F.error q) p ((thresholdRow z).val p (var 0))

theorem fee_le_allowances (p : PTm 1) (ok : Γ ⊢[PRAAx] w.localTest q X l p) :
    Γ ⊢[PRAAx] zle ((w.factors.fees q).val p (var 0)) ((w.allowances q X l).val p (var 0)) := by
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let A := DyadicLift.priced F.lift F.degree (w.allowances q X l) (F.scale q)
    (F.beta q) (F.jet q) (F.units q)
  exact A.minimal_le z F.power (F.copies q) one w.rank F.shape F.gram F.lift (F.error q)
    p _ (pw_one_le Common.one_le_two _) (ZT.eq_refl _) ok

private theorem finite_of_allowances (S : Scale) (A Y : ZB) (v k r γ D U : PTm 1) {M L : PTm 1}
    (hw : S.w = column M L) (divide : Γ ⊢[PRAAx] S.c ≐ l*D)
    (proj : Γ ⊢[PRAAx] zle (ZT.ofNat S.U*total S X) (ZT.ofNat (S.c*γ)))
    (units : Γ ⊢[PRAAx] zle (ZT.ofNat S.U*total S Y) (ZT.ofNat (D*U)))
    (major : Γ ⊢[PRAAx] primeMajorant A (twoAllowances X Y (v*(r+k)) (v*k*l)) S.N) :
    Γ ⊢[PRAAx] finiteEstimate S γ U k v r (total S A) := by
  have paid := two_allowances S A X Y (v*(r+k)) (v*k*l) (S.c*γ) (D*U) hw proj units major
  unfold finiteEstimate
  ipra_zle zsl paid with 𝔞 (v*k*U)*natEq divide

private theorem unit_price (D E u : PTm 1) (a : ZT 1)
    (eq : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat u)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*E)*a) (ZT.ofNat (D*(E*u))) := by
  ipra_zle 0 with -𝔞 (D*E)*ZT.toZ_eq eq

theorem prime_of_allowances
    (far : let z := principalData q q.tailOrder (w.factors.precision q)
      Γ ⊢[PRAAx] le z.far z.exceptionPrime)
    (divide : let z := principalData q q.tailOrder (w.factors.precision q)
      Γ ⊢[PRAAx] (w.factors.scale q).c ≐ l*fact z.far)
    (proj : Γ ⊢[PRAAx] w.projectionTest q X)
    (major : Γ ⊢[PRAAx] primeMajorant (w.factors.fees q) (w.allowances q X l)
      (w.factors.scale q).N) :
    Γ ⊢[PRAAx] w.primeTest q := by
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let S := F.scale q
  have inside : Γ ⊢[PRAAx] le z.far S.N :=
    le_trans far (le_trans (le_succ_self z.exceptionPrime) (le_add_right _ _))
  refine finite_of_allowances X l S (F.fees q) (unitRow z) w.dimension z.rank
    (auxiliaryRank cutoffCoordinate) (w.upperBudget q) (fact z.far) (F.units q)
    (M := (F.price q).mesh) (L := (F.price q).horizon) rfl divide proj ?_ major
  exact unit_price _ _ _ _ (unit_total S z inside)

theorem prime_of_local {M : PRAModel} {x : M.V} (gen : Generated M x)
    (far : let z := principalData q q.tailOrder (w.factors.precision q)
      le z.far z.exceptionPrime ∈ theory M x)
    (divide : let z := principalData q q.tailOrder (w.factors.precision q)
      ((w.factors.scale q).c ≐ l*fact z.far) ∈ theory M x)
    (proj : w.projectionTest q X ∈ theory M x)
    (rows : ∀ p : PTm 1, lt p (w.factors.scale q).N ∈ theory M x → prime p ∈ theory M x →
      w.localTest q X l p ∈ theory M x) :
    w.primeTest q ∈ theory M x := by
  have major : primeMajorant (w.factors.fees q) (w.allowances q X l)
      (w.factors.scale q).N ∈ theory M x := by
    apply (prime_majorant_iff gen _ _ _).mpr
    intro p hi hp
    have ok := rows p hi hp
    ipra_derive [ok]
    exact w.fee_le_allowances q X l p ok
  ipra_derive [far,divide,proj,major]
  exact w.prime_of_allowances q X l far divide proj major

#print axioms fee_le_allowances
#print axioms prime_of_allowances
#print axioms prime_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
