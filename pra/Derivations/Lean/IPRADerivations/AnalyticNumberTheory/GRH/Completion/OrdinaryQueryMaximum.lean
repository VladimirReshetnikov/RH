import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryValuationNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalMaximum

/-! Compute the largest archimedean numerator at the given dimensions. With two extra loss units the original width may be set equal to the rank. -/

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
open TerminalDeterminantProduct (clearing valuationClearing valuationRow
  principalMaximum net_at_maximum height_at_maximum)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (rankFraction)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)
open TerminalRateClearing (denominator)

def maximumHeight (a : Request) (t B Q h r v : PTm 1) :=
  let s := a.movingInputs
  let z := principalData a t B
  principalMaximum s (movingOrder t) B (fieldDiscriminant s) (valuationClearing z h) h r
    (valuationRow z Q h r) (succ (denominatorOf Q)) v

/-- One height comparison with a computed integer replaces the paired
height and net tests, using precisely the same norm and dimensions. -/
def maximumNorms (y : PTm 1) : Prop :=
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
      le one B ∈ Ω ∧ le one (clearing z A*h*r) ∈ Ω ∧
      nonzero Q ∈ Ω ∧ rankFraction s cutoffCoordinate T r v ∈ Ω ∧
      under (zabs (numeratorOf Q)) (denominatorOf Q) (denominator s cutoffCoordinate T B)
        (ZT.ofNat h*maximumHeight a t B Q h r v) ∈ Ω

theorem maximum_iff_valuation (y : PTm 1) : maximumNorms y ↔ valuationNorms y := by
  constructor
  · intro bound M x gen dom guard
    obtain ⟨B,Q,h,r,v,pos,rep,nz,fit,rate⟩ := bound M x gen dom guard
    let a := (ordinary y).actual cutoff y
    let t := a.tailOrder
    let s := a.movingInputs
    let z := principalData a t B
    refine ⟨B,Q,h,r,v,maximumHeight a t B Q h r v,pos,rep,nz,fit,rate,?_⟩
    ipra_derive [rep,supply := dom.ordinary_supply y]
    exact net_at_maximum s (movingOrder t) B (fieldDiscriminant s)
      (valuationClearing z h) h r (valuationRow z Q h r) (succ (denominatorOf Q)) v
      ((a.supply_sources t).impI.ofNil.impE supply) ((a.supply_large t).impI.ofNil.impE supply) rep
  · intro bound M x gen dom guard
    obtain ⟨B,Q,h,r,v,arch,pos,rep,nz,fit,rate,net⟩ := bound M x gen dom guard
    let a := (ordinary y).actual cutoff y
    let t := a.tailOrder
    let s := a.movingInputs
    let z := principalData a t B
    refine ⟨B,Q,h,r,v,pos,rep,nz,fit,?_⟩
    ipra_derive [rep,pos,rate,net,supply := dom.ordinary_supply y]
    exact height_at_maximum s (movingOrder t) B (fieldDiscriminant s)
      (valuationClearing z h) h r (valuationRow z Q h r) (succ (denominatorOf Q)) v
      _ _ arch ((a.supply_sources t).impI.ofNil.impE supply)
      ((a.supply_large t).impI.ofNil.impE supply) rep pos rate net

theorem rh_of_maximum_norms_at_cutoff (h : maximumNorms cutoff) : RHDerivable :=
  rh_of_valuation_norms_at_cutoff ((maximum_iff_valuation _).mp h)

theorem rh_of_maximum_norms (first : maximumNorms cutoff) (_second : maximumNorms (two*cutoff)) :
    RHDerivable := rh_of_maximum_norms_at_cutoff first

#print axioms maximum_iff_valuation
#print axioms rh_of_maximum_norms_at_cutoff
#print axioms rh_of_maximum_norms

open TerminalDeterminantProduct (factor rank width steps increased correction replicate
  finite_of_principal principal_places_valuation principalResidual net_of_principal net_price power_of_log)
open TerminalGainCopies (copies)
open TerminalJoinNearBound (baseLogDen)
open TerminalSourceCredit (count)
open TerminalRateClearing (exact_scale)

variable {Γ : List (Fm PTm 1)}

/-- Use the signed valuation row of Q and fix both original dimensions to r.
The extra allowance is charged before the norm is raised to any power. -/
def fullRankPrice (a : Request) (t B Q h r : PTm 1) :=
  increased a.movingInputs (movingOrder t) B r (maximumHeight a t B Q h r r) 2

private theorem copy_price (a : Request) (t B P h r : PTm 1) (u v : ZT 1)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat (repetitions a t B*P*h)*u) v) :
    let s := a.movingInputs
    let T := movingOrder t
    Γ ⊢[PRAAx] zle (ZT.ofNat (repetitions a t B*P*h)*increased s T B r u 2)
      (increased s T B (rank s T B (P*h*r)) v 2) := by
  intro s T
  ipra_zle [s,T,increased,rank,repetitions] zsl paid

/-- A single cap on the original rational norm suffices. Its prime
valuations determine the correction, and copies absorb the clearing
factor and norm degree without requiring any rank comparison. -/
theorem scalar_of_full_rank_price (a : Request) (t B Q h r : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) a.N)
    (supply : Γ ⊢[PRAAx] a.supplyGuard t)
    (pos : Γ ⊢[PRAAx] le one B) (mult : Γ ⊢[PRAAx] le one (h*r))
    (rate : Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q)
      (denominator a.movingInputs cutoffCoordinate (movingOrder t) B)
      (ZT.ofNat h*fullRankPrice a t B Q h r)) :
    Γ ⊢[PRAAx] ScalarElevenCofinal.scalarAtCutoff11 a.movingInputs (movingOrder t) B := by
  let s := a.movingInputs
  let T := movingOrder t
  let z := principalData a t B
  let A := valuationClearing z h
  let R := valuationRow z Q h r
  let P := clearing z A
  let J := repetitions a t B
  let k := P*h*r
  let D := denominator s cutoffCoordinate T B
  let extra := succ (denominatorOf Q)
  let N := count z+extra
  let V := maximumHeight a t B Q h r r
  let W := principalResidual s T B (fieldDiscriminant s) A h r R extra
  have src := (a.supply_sources t).impI.ofNil.impE supply
  have large := (a.supply_large t).impI.ofNil.impE supply
  have far := ((prime_of_supply a t B hN).impI.ofNil.impE supply).andE₂.andE₂.andE₂.andE₁
  have hd := (exact_scale s cutoffCoordinate T B src.andE₁ src.andE₂ large pos).andE₁
  have hf := CenteredGeometricPrimeModelGuard.totient_positive _
    (SpreadWeightLogNear.far_cutoff_guards s _ T src.andE₁ src.andE₂ large).andE₂.andE₁
  have hz : Γ ⊢[PRAAx] le one z.baseLogDen := GammaEulerMesh.factorial_positive _
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_mul _ _ (GammaEulerMesh.factorial_positive _)
    (Common.one_le_mul _ _ (OrderTactics.one_le_of_mul_left mult) (Common.one_le_mul _ _ hz hz))
  have rep : Γ ⊢[PRAAx] le one (P*h*r) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.one_le_mul _ _ hp mult)
  have fit : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate T r r := by
    unfold rankFraction
    ipra_le 𝔞 r
  let w := normWitness a t B (correction z A r R) Q P h
  let u := fullRankPrice a t B Q h r
  refine w.scalar_at_price a t B k (ZT.ofNat (J*P*h)*u) 2 hN supply pos rep ?_ ?_
  · have nz : Γ ⊢[PRAAx] nonzero Q := rate.andE₁.andE₁
    have finite := finite_of_principal z R A h r Q N hz (principal_places_valuation z Q h r N)
    have loc := replicate z (correction z A r R) Q P h r N (factor s T)
      (baseLogDen s cutoffCoordinate T B) finite
    have log := RationalLogarithmRate.replicated_log_of_cap Q _ _ D J P h u hd nz
      (RationalLogarithmRate.absolute_cap Q) rate
    exact .andI nz (.andI loc (power_of_log Q (J*P) D _ _ hd log (IntOrder.zle_refl _)))
  · have net := net_at_maximum s T B (fieldDiscriminant s) A h r R extra r src large rep
    have copied := net_of_principal s T B (fieldDiscriminant s) A h r R extra r V src large
      pos far fit net
    exact copy_price a t B P h r V _ (net_price s T B (fieldDiscriminant s) (rank s T B k)
      (width s T B k) (steps s T B k) (copies (correction z A r R) (J*h)) extra
      (ZT.ofNat (J*P*h)*V) (ZT.ofNat (J*h)*W) hf copied)

#print axioms scalar_of_full_rank_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
