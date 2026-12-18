import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCenteredTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateMeanPayment

/-! # Necessary centered estimate at the volume mesh

Drop the nonnegative column price, level slack and complementary gap.
The harmonic-mean errors use at most one further cubic unit per selected
column. What remains is a bound on the prime observations alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassNecessary

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarObservations (gainAmount)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (completionCost)
open TerminalRateAccount (classTest centeredBalance class_test_iff_centered schedule demand)
open TerminalRateClassChange (meanError levelSlack)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)

variable {Γ : List (Fm PTm 1)}

def charges (r v ℓ w A : PTm 1) := num 3*r*ℓ+v*(ℓ+w)+A

private theorem reduce (K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn : PTm 1)
    (b : ZT 1) (hb : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b)
    (hE : Γ ⊢[PRAAx] le one E) (hq : Γ ⊢[PRAAx] le one q)
    (price : Γ ⊢[PRAAx] le (num 100*(K*a*(m*d+num 32*f*G))) (F*ℓ))
    (h : Γ ⊢[PRAAx] centeredBalance K S E F r v m k a Δ ℓ w A u q Z f base G d R gp gn b) :
    Γ ⊢[PRAAx] le (K*r*m*base*gp) (K*r*m*base*gn+q*Z*S*F*charges r v ℓ w A) := by
  have room : Γ ⊢[PRAAx] le (K*a*(m*d+num 32*f*G)) (q*F*ℓ) := by
    ipra_le! with [price,mul_le_mul_left (F*ℓ) hq]
  let out := K*r*m*base*gn+q*Z*S*F*charges r v ℓ w A
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat (E*(K*r*m*base*gp))) (ZT.ofNat (E*out)) := by
    unfold centeredBalance at h
    dsimp only [out,charges]
    ipra_zle zsl h + 𝔞 (q*Z*E*K*r*S*F)*zsl hb + 𝔞 (r*E*S*Z)*sl room +
      sl (zero_le (q*Z*E*(K*r*F+S*F*succ (succ (two+two+u*(two+two))))+K*r*S*Z*R+q*Z*K*monus v r*m*k*Δ))
  exact Common.mul_cancel_le hE (le_congr (add_zero _) (add_zero _) bound)

theorem scheduled (s : Inputs) (t B D r v : PTm 1) (z : Chart) (b : ZT 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hb : Γ ⊢[PRAAx] zle (ZT.ofNat zero) b)
    (h : Γ ⊢[PRAAx] classTest s t B D r v z b) :
    let x := cutoffCoordinate
    let p := level s x t D
    let o := data s x t B p
    let a := schedule s x t B p D r z
    let J := phi s.leftModulus*(o.far*fact x)
    let K := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let A := completionCost o.far o.base ℓ r v
    let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x a.mesh a.horizon
    Γ ⊢[PRAAx] le (K*r*o.lifts*o.base*g true)
      (K*r*o.lifts*o.base*g false+J*fact o.far*fact a.horizon*charges r v ℓ (loss s x t B) A) := by
  intro x p o a J K ℓ A g
  let f := fullCount s.leftModulus x
  let M := a.mesh
  let L := a.horizon
  let F := fact L
  let d := meanError s x t B D M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have clock := TerminalGainArchSharedClock.paid s x t D (succ (demand z o r K))
    (z.extent o) sources.andE₁ sources.andE₂ places
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have count := cofinal_count_bounds s x t places sources.andE₁.andE₁ six
  have hE : Γ ⊢[PRAAx] le one (levelPower f) := Common.one_le_mul _ _ Common.one_le_two count.andE₁
  have hq := CenteredGeometricPrimeModelGuard.totient_positive s.leftModulus sources.andE₁.andE₁
  have mean := (TerminalRateClassChange.at_discriminant s x t B D M L left right sources large div hB
    bounds clock.andE₁ clock.andE₂.andE₁).andE₁
  have price := TerminalRateMeanPayment.cofinal s x t B p M F d left right sources.andE₁ sources.andE₂
    places hB (le_trans (le_add_right _ _) clock.andE₁) mean
  have issued := (class_test_iff_centered s t B D r v z b left right sources large div hB bounds).mp h
  exact reduce K (fact o.far) (levelPower f) F r v o.lifts o.rank (x*o.base) (amount s x t B D M L)
    ℓ (loss s x t B) A z.auxiliary (phi s.leftModulus) (o.far*fact x) f o.base
    (logNum M F o.base) d (levelSlack s x t B D M L) (g true) (g false) b hb hE hq price issued

#print axioms scheduled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassNecessary
