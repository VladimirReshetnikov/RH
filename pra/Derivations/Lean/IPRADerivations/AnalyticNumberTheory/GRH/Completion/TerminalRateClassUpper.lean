import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClassTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLevelSlack

/-! # An upper estimate on the class-one sum at a prescribed mesh

Keep the signed difference of the two prime observations. The term
involving 32 times the base logarithm occurs on both sides of the
level estimate. Cancelling it leaves a constant per place. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainScalarObservations (gainAmount)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

private theorem eliminate (q Z S c m H R E b gp gn a P X d f A F K r U : PTm 1)
    (pos : Γ ⊢[PRAAx] le one (q*Z))
    (count : Γ ⊢[PRAAx] f ≐ c*q)
    (balance : Γ ⊢[PRAAx] q*Z*(S*c*m*H)+S*Z*R+E*m*b*gp ≐
      q*Z*(S*c*E*a*P+E*m*X)+E*m*b*gn+E*S*a*Z*(m*d+num 32*f*A))
    (room : Γ ⊢[PRAAx] le R (f*E*a*(num 4*F+num 32*A)))
    (price : Γ ⊢[PRAAx] le (K*r*m*b*gp) (K*r*m*b*gn+q*Z*S*F*U)) :
    Γ ⊢[PRAAx] le (K*r*(S*c*E*a*P+E*m*X))
      (K*r*S*c*(m*H+num 4*E*a*F)+E*S*F*U) := by
  apply Common.mul_cancel_le pos
  ipra_le 𝔞 (K*r*S*Z)*sl room + 𝔞 E*sl price + 𝔞 (K*r*E*S*a*Z*m*d)
    with 𝔞 (K*r)*natEq balance - 𝔞 (K*r*S*Z*num 4*E*a*F)*natEq count

theorem class_upper (s : Inputs) (x t B D M L r U : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L)
    (price : Γ ⊢[PRAAx] TerminalRateClassTransfer.test s x t B M L r U) :
    let p := level s x t D
    let z := data s x t B p
    let a := x*z.base
    let c := totalPlaceCount x
    let S := fact z.far
    let E := levelPower (fullCount s.leftModulus x)
    let F := fact L
    let K := denominator s x t B
    let H := jet M L E (periodAt s x t D M L) a
    let X := classOne z (column M L) z.far (var 0)
    Γ ⊢[PRAAx] le (K*r*(S*c*E*a*logNum M F p+E*z.lifts*X))
      (K*r*S*c*(z.lifts*H+num 4*E*a*F)+E*S*F*U) := by
  intro p z a c S E F K H X
  let g (i : Bool) := gainAmount i (atNear s x t) (length z.places) c x M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have far := fixed_scale_separation s x t B sources.andE₁ sources.andE₂ places hB
  have high : Γ ⊢[PRAAx] le one z.far :=
    le_trans far.andE₁ (le_trans (le_base_pw (Common.one_le_succ (num 999999))) far.andE₂.andE₁)
  have pos := Common.one_le_mul _ _ (totient_positive s.leftModulus sources.andE₁.andE₁)
    (Common.one_le_mul _ _ high (factorial_positive x))
  have bal := at_discriminant s x t B D M L left right sources large div hB bounds mesh horizon
  have cap := TerminalRateLevelSlack.cofinal s x t B D M L left sources large div hB bounds mesh horizon
  exact eliminate (phi s.leftModulus) (z.far*fact x) S c z.lifts H (levelSlack s x t B D M L)
    E z.base (g true) (g false) a (logNum M F p) X (meanError s x t B D M L) (fullCount s.leftModulus x)
    (logNum M F z.base) F K r U pos (full_count_eq _ _ sources.andE₁.andE₁ six) bal.andE₂ cap price

#print axioms class_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassChange
