import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMaximum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCeilingTest

/-! Test the height at the computed maximum with arithmetic on positive rational bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open OrdinaryInvolutionQueryRule (Request)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalDeterminantProduct (clearing valuationClearing)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (top bottom fits under_of_ceiling)
open TerminalRateClearing (denominator exact_scale)

/-- The relaxed test at the maximum is necessary for these witnesses.
The full-rank price below makes either test sufficient for ordinary RH. -/
def ceilingNorms (y : PTm 1) (reserve : Bool) : Prop :=
  let a := (ordinary y).actual cutoff y
  let t := a.tailOrder
  let s := a.movingInputs
  let T := movingOrder t
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (a.cofinalGuard t) ![x] →
    ∃ (B : PTm 1) (Q h r v : PTm 1),
      let z := principalData a t B
      let A := valuationClearing z h
      let Ω := theory M x
      let D := denominator s cutoffCoordinate T B
      let bound := ZT.ofNat h*maximumHeight a t B Q h r v
      let num := if reserve then bound-ZT.ofNat one else bound
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      le (zabs (numeratorOf Q)*bottom D num) (top D num*denominatorOf Q) ∈ Ω

theorem ordinary_scale_pos {M : PRAModel} {x : M.V} (y B : PTm 1)
    (dom : dominates M x) (pos : le one B ∈ theory M x) :
    let a := (ordinary y).actual cutoff y
    le one (denominator a.movingInputs cutoffCoordinate (movingOrder a.tailOrder) B) ∈
      theory M x := by
  intro a
  ipra_derive [pos,supply := dom.ordinary_supply y]
  have src := (a.supply_sources a.tailOrder).impI.ofNil.impE supply
  exact (exact_scale a.movingInputs _ _ B src.andE₁ src.andE₂
    ((a.supply_large a.tailOrder).impI.ofNil.impE supply) pos).andE₁

theorem ceiling_of_maximum (y : PTm 1) (bound : maximumNorms y) : ceilingNorms y false := by
  intro M x gen dom guard
  obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,rate⟩ := bound M x gen dom guard
  refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
  ipra_derive [hd := ordinary_scale_pos y B dom pos,rate]
  exact fits _ _ _ _ hd rate

theorem maximum_of_reserved_ceiling (y : PTm 1) (bound : ceilingNorms y true) :
    maximumNorms y := by
  intro M x gen dom guard
  obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,test⟩ := bound M x gen dom guard
  let a := (ordinary y).actual cutoff y
  refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
  ipra_derive [hd := ordinary_scale_pos y B dom pos,nz,test]
  exact under_of_ceiling _ _ _ (ZT.ofNat h*maximumHeight a a.tailOrder B Q h r v)
    hd (.andI nz (RationalNormalForm.denominator_positive Q)) test

theorem rh_of_reserved_ceilings_at_cutoff (h : ceilingNorms cutoff true) : RHDerivable :=
  rh_of_maximum_norms_at_cutoff (maximum_of_reserved_ceiling _ h)

theorem rh_of_reserved_ceilings (first : ceilingNorms cutoff true)
    (_second : ceilingNorms (two*cutoff) true) :
    RHDerivable := rh_of_reserved_ceilings_at_cutoff first

#print axioms ceiling_of_maximum
#print axioms maximum_of_reserved_ceiling
#print axioms rh_of_reserved_ceilings_at_cutoff
#print axioms rh_of_reserved_ceilings

open TerminalDeterminantProduct (perCopy)
open TerminalJoinNearBound (farCutoff base far_cutoff_and_base loss)
open TerminalAmountReserve (level funded)

variable {Γ : List (Fm PTm 1)}

/-- The rank fraction bounds the original width surcharge by 0.702
loss units per retained dimension. Two units cover it and both roundings.
The signed floor f is independent of the width. -/
private theorem full_rank_margin (h r v ℓ U : PTm 1) (f : ZT 1)
    (mult : Γ ⊢[PRAAx] le one (h*r))
    (ratio : Γ ⊢[PRAAx] le (num 10*v) (num 11*r))
    (pos : Γ ⊢[PRAAx] le one ℓ) (fund : Γ ⊢[PRAAx] le (num 100*ℓ) U) :
    Γ ⊢[PRAAx] zle (ZT.ofNat h*(ZT.ofNat (perCopy r v ℓ U)+f)+ZT.ofNat one)
      (ZT.ofNat h*(ZT.ofNat (perCopy r r ℓ U)+f+ZT.ofNat (num 2*r*U))-ZT.ofNat one) := by
  have unit := Common.one_le_mul _ _ (OrderTactics.one_le_of_mul_right mult) pos
  have gap : Γ ⊢[PRAAx] le (perCopy r v ℓ U+two) (perCopy r r ℓ U+num 2*r*U) := by
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 9))
    ipra_le [perCopy] 𝔞 (two*ℓ+num 7*U)*sl ratio + 𝔞 r*sl fund +
      20*sl unit + 12*𝔞 (r*U) + 78*𝔞 (r*ℓ)
  ipra_zle [perCopy] 𝔞 h*sl gap + 2*sl (OrderTactics.one_le_of_mul_left mult)

def fullRankTest (a : Request) (t B Q h r : PTm 1) :=
  let D := denominator a.movingInputs cutoffCoordinate (movingOrder t) B
  let u := ZT.ofNat h*fullRankPrice a t B Q h r-ZT.ofNat one
  le (zabs (numeratorOf Q)*bottom D u) (top D u*denominatorOf Q)

/-- The previous ceiling at the maximum, even without its rounding
reserve, implies the new test. Compare through the logarithm, since the
rounding clock of the rational ceiling depends on the exponent. -/
theorem full_rank_test_of_ceiling (a : Request) (t B Q h r v : PTm 1)
    (supply : Γ ⊢[PRAAx] a.supplyGuard t)
    (pos : Γ ⊢[PRAAx] le one B) (mult : Γ ⊢[PRAAx] le one (h*r))
    (nz : Γ ⊢[PRAAx] nonzero Q)
    (fit : Γ ⊢[PRAAx] rankFraction a.movingInputs cutoffCoordinate (movingOrder t) r v)
    (test : let D := denominator a.movingInputs cutoffCoordinate (movingOrder t) B
      let u := ZT.ofNat h*maximumHeight a t B Q h r v
      Γ ⊢[PRAAx] le (zabs (numeratorOf Q)*bottom D u) (top D u*denominatorOf Q)) :
    Γ ⊢[PRAAx] fullRankTest a t B Q h r := by
  let s := a.movingInputs
  let x := cutoffCoordinate
  let T := movingOrder t
  let D := denominator s x T B
  let u := ZT.ofNat h*maximumHeight a t B Q h r v
  have src := (a.supply_sources t).impI.ofNil.impE supply
  have large := (a.supply_large t).impI.ofNil.impE supply
  have hd := (exact_scale s x T B src.andE₁ src.andE₂ large pos).andE₁
  have pay := funded s x T B src.andE₁ src.andE₂ large pos
  have guards := far_cutoff_and_base s x T B src.andE₁ src.andE₂ large pos
  have ratio : Γ ⊢[PRAAx] le (num 10*v) (num 11*r) := by
    ipra_cases (le_total r v) as [rv,vr] with [fit,guards]
    · exact TerminalSignedComparison.original_rank_budget r v (farCutoff s x T) (base s x T)
        rv guards.andE₁ guards.andE₂ fit
    · ipra_le 10*sl vr + 𝔞 r
  have source := Prf.andI nz (RationalNormalForm.denominator_positive Q)
  have log := RationalLogarithmRate.rate_order _ _ D u hd source
    (le_congr (.eqRefl _) (mul_comm _ _) test)
  have margin : Γ ⊢[PRAAx] zle (u+ZT.ofNat one)
      (ZT.ofNat h*fullRankPrice a t B Q h r-ZT.ofNat one) :=
    full_rank_margin h r v (level s x T B) (loss s x T B) _ mult ratio pay.andE₁ pay.andE₂
  exact fits _ _ D _ hd (RationalLogarithmRate.under_weaken hd (.andI source log) margin)

/-- Four terms and one integer test. The original dimension, correction
table, repetition count and archimedean numerator are all eliminated. -/
def fullRankCeilings (y : PTm 1) : Prop :=
  let a := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    a.cofinalGuard a.tailOrder ∈ theory M x →
    ∃ B Q h r : PTm 1, le one B ∈ theory M x ∧ le one (h*r) ∈ theory M x ∧
      nonzero Q ∈ theory M x ∧ fullRankTest a a.tailOrder B Q h r ∈ theory M x

theorem full_rank_of_ceilings (y : PTm 1) (bound : ceilingNorms y false) : fullRankCeilings y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,test⟩ := bound M x gen dom guard
  have mult : le one (h*r) ∈ theory M x := by
    ipra_derive [rep]
    exact Common.one_le_mul _ _ (OrderTactics.one_le_of_mul_right (OrderTactics.one_le_of_mul_left rep))
      (OrderTactics.one_le_of_mul_right rep)
  refine ⟨B,Q,h,r,pos,mult,nz,?_⟩
  ipra_derive [pos,mult,nz,fit,test,supply := dom.ordinary_supply y]
  exact full_rank_test_of_ceiling a a.tailOrder B Q h r v supply pos mult nz fit test

theorem scalar_models_of_full_rank (y : PTm 1) (bound : fullRankCeilings y) : scalarModels y := by
  intro M x gen dom guard
  let a := (ordinary y).actual cutoff y
  obtain ⟨B,Q,h,r,pos,mult,nz,test⟩ := bound M x gen dom guard
  have hd := ordinary_scale_pos y B dom pos
  refine ⟨B,pos,?_⟩
  change ScalarElevenCofinal.scalarAtCutoff11 a.movingInputs (movingOrder a.tailOrder) B ∈ theory M x
  ipra_derive [pos,mult,nz,test,hd,supply := dom.ordinary_supply y]
  exact scalar_of_full_rank_price a a.tailOrder B Q h r (le_add_left _ _) supply pos mult
    (under_of_ceiling _ _ _ _ hd (.andI nz (RationalNormalForm.denominator_positive Q)) test)

theorem rh_of_full_rank_ceilings (bound : fullRankCeilings cutoff) : RHDerivable :=
  rh_of_scalar_at_cutoff (scalar_models_of_full_rank _ bound)

theorem rh_of_unreserved_ceilings (bound : ceilingNorms cutoff false) : RHDerivable :=
  rh_of_full_rank_ceilings (full_rank_of_ceilings _ bound)

#print axioms full_rank_test_of_ceiling
#print axioms full_rank_of_ceilings
#print axioms scalar_models_of_full_rank
#print axioms rh_of_full_rank_ceilings
#print axioms rh_of_unreserved_ceilings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
