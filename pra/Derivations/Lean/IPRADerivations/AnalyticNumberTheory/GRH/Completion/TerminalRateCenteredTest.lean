import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassLedger

/-! # Centered form of the source-volume test

Replace the class-one sum and the marked jets simultaneously by the signed
prime remainder at the same mesh. Both comparisons are exact, including
the rounding reserve, the log mean discrepancy and the level slack. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainScalarObservations (gainAmount)
open TerminalGainWeight (column)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClassChange (meanError levelSlack)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount periodAt)

variable {Γ : List (Fm PTm 1)}

def centeredBalance (K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn : PTm 1) (b : ZT 1) :=
  let j := succ (two+two+u*(two+two))
  zle (ZT.ofNat (q*Z*E)*(ZT.ofNat (K*r)*(ZT.ofNat (S*F)*b + ZT.ofNat F) +
      ZT.ofNat (S*F*succ j)) + ZT.ofNat (K*r*(S*Z*R+E*m*base*gp)+q*Z*K*monus v r*m*k*Δ))
    (ZT.ofNat (q*Z*S*E*F*(two*(r*ℓ)+v*(ℓ+w)+A)+K*r*(E*m*base*gn+E*S*a*Z*(m*d+num 32*f*G))))

theorem class_iff_centered (K S E F r v m k c H a P Δ ℓ w A u X q Z f base G d R gp gn : PTm 1)
    (b : ZT 1) (hq : Γ ⊢[PRAAx] le one (q*Z))
    (bal : Γ ⊢[PRAAx] q*Z*(S*c*m*H)+S*Z*R+E*m*base*gp ≐
      q*Z*(S*c*E*a*P+E*m*X)+E*m*base*gn+E*S*a*Z*(m*d+num 32*f*G)) :
    (Γ ⊢[PRAAx] classBalance K S E F r v m k c H a P Δ ℓ w A u X b) ↔
      (Γ ⊢[PRAAx] centeredBalance K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn b) := by
  dsimp only [classBalance,complementNet,centeredBalance]
  constructor
  · intro h
    ipra_zle 𝔞 (q*Z)*zsl h with -𝔞 (K*r)*natEq bal
  · intro h
    apply LeanProofs.IPRA.AlgebraTactics.zt_mul_le_cancel_nat_left hq
    ipra_zle zsl h with 𝔞 (K*r)*natEq bal

variable (s : Inputs) (t B D r v : PTm 1) (z : Chart)

def centeredTest (b : ZT 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let f := fullCount s.leftModulus x
  let ℓ := TerminalAmountReserve.level s x t B
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x M L
  centeredBalance (denominator s x t B) (fact o.far) (levelPower f) F r v o.lifts o.rank
    (x*o.base) (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v)
    z.auxiliary (phi s.leftModulus) (o.far*fact x) f o.base (logNum M F o.base)
    (meanError s x t B D M L) (levelSlack s x t B D M L) (g true) (g false) b

theorem class_test_iff_centered (b : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    (Γ ⊢[PRAAx] classTest s t B D r v z b) ↔ (Γ ⊢[PRAAx] centeredTest s t B D r v z b) := by
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let K := denominator s x t B
  let a := schedule s x t B p D r z
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let ℓ := TerminalAmountReserve.level s x t B
  let c := totalPlaceCount x
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) c x M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K))
    (z.extent o) sources.andE₁ sources.andE₂ places
  have bal := TerminalRateClassChange.at_discriminant s x t B D M L left right sources large div hB
    bounds clock.andE₁ clock.andE₂.andE₁
  have far := cofinal_cutoff_bounds s x t sources.andE₁ sources.andE₂ places
  have hN : Γ ⊢[PRAAx] le one o.far := le_trans far.andE₂.andE₁ far.andE₂.andE₂.andE₁
  have hq := CenteredGeometricPrimeModelGuard.totient_positive s.leftModulus sources.andE₁.andE₁
  have hZ := Common.one_le_mul _ _ hN (GammaEulerMesh.factorial_positive x)
  exact class_iff_centered K (fact o.far) E F r v o.lifts o.rank c
    (jet M L E (periodAt s x t D M L) (x*o.base)) (x*o.base) (logNum M F p)
    (amount s x t B D M L) ℓ (loss s x t B) (completionCost o.far o.base ℓ r v) z.auxiliary
    (classOne o (column M L) o.far (var 0)) (phi s.leftModulus) (o.far*fact x) f o.base
    (logNum M F o.base) (meanError s x t B D M L) (levelSlack s x t B D M L) (g true) (g false)
    b (Common.one_le_mul _ _ hq hZ) bal.andE₂

#print axioms class_iff_centered
#print axioms class_test_iff_centered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
