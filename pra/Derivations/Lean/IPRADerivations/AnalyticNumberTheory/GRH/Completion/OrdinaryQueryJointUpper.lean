import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryJetGap

/-! # Pay both the jet gap and the rounding from the source credit

Reserving fourteen units per place and unit of length leaves all
principal jets and both level terms. The remaining part of the
source credit is independent of both mesh indices. -/

set_option autoImplicit false
set_option maxHeartbeats 6590000
set_option maxRecDepth 63700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength le_two_pow_strictBinaryLength)
open CubicLogarithmBudget (sourceScale sourceCost)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds full_count_eq)
open FinalLevelTargetPower (levelPower)
open GaussianCoefficientNameBounds (unit)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open TerminalGainArchScaledJet (jet)
open TerminalLongFormBudget (rankFactor)
open TerminalRateDirection (periodAt)
open TerminalRateHeckeBudget (cofinal_rank_bounds)
open TerminalRateJetCenter (precision)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def sourceRest :=
  let x := cutoffCoordinate
  let z := principalData q q.tailOrder one
  let f := fullCount q.movingInputs.leftModulus x
  monus (z.lifts*unit (precision x)*liftSourceCost q) (num 14*liftCoefficient q*f*(x*z.base))

theorem source_split (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let x := cutoffCoordinate
    let z := principalData q q.tailOrder one
    let f := fullCount q.movingInputs.leftModulus x
    Γ ⊢[PRAAx] z.lifts*unit (precision x)*liftSourceCost q ≐
      num 14*liftCoefficient q*f*(x*z.base)+sourceRest q := by
  intro x z f
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let m := z.lifts
  let b := z.base
  let G := unit (precision x)
  let R := sourceScale b (num 192) m
  let d := strictBinaryLength b
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have high := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have sq : Γ ⊢[PRAAx] le x (m*m) :=
    (cofinal_rank_bounds s x t one (fieldPrime s t) src.andE₁ src.andE₂ high
      (le_refl one)).andE₂.andE₂
  have wide : Γ ⊢[PRAAx] le (pw two (num 34)) b :=
    (TerminalGainCofinalSource.geometry s x t one (fieldPrime s t)
      src.andE₁ src.andE₂ high (le_refl _)).andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hd := le_of_pw_two_le (le_trans wide (le_two_pow_strictBinaryLength b))
  have digits : Γ ⊢[PRAAx] le (num 14*num 64) (d*d) :=
    le_trans (by ipra_le!) (Common.mul_le_mul hd hd)
  have count : Γ ⊢[PRAAx] f ≐ z.placeCount := full_count_eq _ _ src.andE₁.andE₁ (modulus_six q)
  have raw : Γ ⊢[PRAAx] le (z.placeCount*m*b*(d*d)*R) (liftSourceCost q) := le_add_left _ _
  apply eq_add_of_le
  have amount := Common.mul_le_mul (Common.mul_le_mul digits sq) (mul_le_mul_right (G*R*b)
    (le_congr (.eqRefl f) count (le_refl _)))
  ipra_le [liftCoefficient,G,R,x,b,m,d,z] sl amount + 𝔞 (m*G)*sl raw

def jointLiftUpper (r v e : PTm 1) :=
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  let f := fullCount s.leftModulus x
  let c := totalPlaceCount x
  let E := levelPower f
  let a := x*z.base
  let h := f*z.lifts*pw (auxiliaryRank x) (num 8)
  let I := fieldDiscriminant s
  let fee := w.factors.price q
  let M := fee.mesh
  let L := fee.horizon
  let K := liftCoefficient q
  let F := fact L
  let Y := logNum M F z.exceptionPrime
  let H := jet M L E (periodAt s x t I M L) a
  ZT.ofNat (K*e*r*E*a*c*Y) -
    ZT.ofNat (K*e*r*(z.lifts*c*H+E*h*Y)+F*e*v*E*sourceRest q)

theorem joint_lift_upper (r v e : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hr : Γ ⊢[PRAAx] le one r) (rv : Γ ⊢[PRAAx] le r v) (he : Γ ⊢[PRAAx] le one e) :
    let z := principalData q q.tailOrder one
    let F := fact (w.factors.price q).horizon
    (Γ ⊢[PRAAx] le (rankFactor z.far z.base*monus v r) r) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat F*(liftOrder q v e+ZT.ofNat one) +
      ZT.ofNat (liftCoefficient q*e*r)*w.shortInversePrice q) (w.jointLiftUpper q r v e)) := by
  intro z F gap
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  let f := fullCount s.leftModulus x
  let b := z.base
  let a := x*b
  let E := levelPower f
  let K := liftCoefficient q
  let G := unit (precision x)
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have high := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have sq := TerminalGainCofinalSource.geometry s x t one (fieldPrime s t)
    src.andE₁ src.andE₂ high (le_refl _)
  have hx := le_trans (Common.one_le_succ (num 3)) sq.andE₁
  have hb : Γ ⊢[PRAAx] le one b := le_trans (pw_one_le hx _) sq.andE₂.andE₂.andE₂.andE₂.andE₁
  have hf := (cofinal_count_bounds s x t high src.andE₁.andE₁ (modulus_six q)).andE₁
  have hs := source_lift_scales q (precision x) G (num 192) guard (le_refl _) (le_refl _)
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_mul _ _ hs.andE₂.andE₁
    (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hs.andE₂.andE₂)
  have positive : Γ ⊢[PRAAx] le one (K*e*v*E*f*a) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
      (Common.one_le_mul _ _ hK he) (le_trans hr rv)) hs.andE₁) hf) (Common.one_le_mul _ _ hx hb)
  have rb := Common.mul_le_mul rv (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx))
  have mb : Γ ⊢[PRAAx] le (z.lifts*b) a := (cancellation_bounds q one guard).andE₂.andE₂
  have jet := w.jet_gap q r v hN guard gap
  have price := w.joint_lift_price q r v e hN guard rv
  ipra_zle [jointLiftPrice,jointLiftUpper,K,E,a,b,f,x,z,s,F]
    zsl price + 𝔞 (K*e)*sl jet + 𝔞 (K*e*E*F*f)*sl rb +
    𝔞 (num 5*F*e*v*K*E*f)*sl mb + 𝔞 (num 4*F)*sl positive +
    𝔞 (num 4*K*e*E*F*f*a)*sl rv with 𝔞 (F*e*v*E)*natEq (source_split q guard)

#print axioms source_split
#print axioms joint_lift_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
