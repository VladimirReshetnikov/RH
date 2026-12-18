import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ComplementCost
import IPRADerivations.Foundations.SignedFloorComparison

/-! Exact form of the geometry threshold. The jet debit survives on
the unselected columns only. No sign assumption on the residual margin
is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SignedFloor (le_shifted_floor_iff)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount jets periodAt)

variable {Γ : List (Fm PTm 1)}

def complementNet (K S E F r v m k c H a P U Δ ℓ w A : PTm 1) :=
  ZT.ofNat (K*r*S*c)*(ZT.ofNat (m*H) - ZT.ofNat (E*a*P)) +
    ZT.ofNat (K*r*m*k*E*U) - ZT.ofNat (K*monus v r*m*k*Δ) +
    ZT.ofNat (S*E*F*(two*(r*ℓ) + v*(ℓ+w) + A))

private theorem net_balance (K S E F r v m k c H a P U Δ ℓ w A J : PTm 1)
    (hr : Γ ⊢[PRAAx] le r v) (gap : Γ ⊢[PRAAx] E*U+Δ ≐ S*J) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat S * (ZT.ofNat (K*r)*(ZT.ofNat (m*(c*H+k*J)) - ZT.ofNat (E*a*c*P)) +
        ZT.ofNat (E*F*(two*(r*ℓ)))) + ZT.ofNat (S*E*F*v*(ℓ+w)) +
        ZT.ofNat (S*E*F*A) - ZT.ofNat (K*v*m*k*Δ))
      (complementNet K S E F r v m k c H a P U Δ ℓ w A) := by
  unfold complementNet
  have e := natEq (ComplementCost.split hr gap)
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [Q.mk_mul,Q.mk_add,map_mul,map_add] at e ⊢
  linear_combination 𝔞 K * 𝔞 m * 𝔞 k * e

variable (s : Inputs) (t B D r v : PTm 1) (z : Chart)

def residualAllowance :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let E := levelPower (fullCount s.leftModulus x)
  let ℓ := TerminalAmountReserve.level s x t B
  complementNet (denominator s x t B) (fact o.far) E F r v o.lifts o.rank (totalPlaceCount x)
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M F p)
    (allUnits o (column M L) o.far (var 0)) (amount s x t B D M L) ℓ
    (loss s x t B) (completionCost o.far o.base ℓ r v)

theorem available_eq_residual
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hr : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] ZT.eq (geometryAllowance s t B D r v z).available
      (residualAllowance s t B D r v z) := by
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let K := denominator s x t B
  let a := schedule s x t B p D r z
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K))
    (z.extent o) sources.andE₁ sources.andE₂ places
  have gap := TerminalRateDirection.at_discriminant s x t B D a.mesh a.horizon left
    sources.andE₁ sources.andE₂ large div hB bounds clock.andE₁ clock.andE₂.andE₁
  exact net_balance K (fact o.far) (levelPower (fullCount s.leftModulus x)) (fact a.horizon)
    r v o.lifts o.rank (totalPlaceCount x) _ (x*o.base) (logNum a.mesh (fact a.horizon) p)
    _ _ _ _ _ (jets s x t B D a.mesh a.horizon) hr gap.andE₁

theorem threshold_iff (u : PTm 1) (q : ZT 1)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (h : Γ ⊢[PRAAx] ZT.eq (geometryAllowance s t B D r v z).available
      (residualAllowance s t B D r v z)) :
    let g := geometryAllowance s t B D r v z
    (Γ ⊢[PRAAx] zle q (g.threshold u)) ↔
      (Γ ⊢[PRAAx] zle (ZT.ofNat g.weight * (q + ZT.ofNat (succ (two+two+u*(two+two)))))
        (residualAllowance s t B D r v z)) :=
  le_shifted_floor_iff _ q (geometry_allowance_positive s t B D r v z hf) h

#print axioms available_eq_residual
#print axioms threshold_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
