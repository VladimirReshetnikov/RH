import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeFees

/-! Read the original terminal cubic unit at the same denominator as
the determinant prices. The rank and exceptional prime play no role. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeScale

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open EffectiveIndexPayment (errorUnit indexCharge)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalAmountReserve (level)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (amounts)
open TerminalJoinComparison (lossScale lossWeight)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (coefficient common denominator exact_scale)

variable {Γ : List (Fm PTm 1)}

theorem cube (L : PTm 1) : Γ ⊢[PRAAx] pw L (num 3) ≐ L*L*L :=
  (pw_succ L two).eqTrans (congrMul (Common.pw_two L) (.eqRefl _))

private theorem fourth (L : PTm 1) :
    Γ ⊢[PRAAx] pw L (num 4) ≐ L*L*L*L :=
  (pw_succ L (num 3)).eqTrans (congrMul (cube L) (.eqRefl _))

private theorem exchange (A L Z G : PTm 1) :
    Γ ⊢[PRAAx] indexCharge one one A L Z G*L ≐ A*pw L (num 4)*G*Z := by
  unfold indexCharge errorUnit
  ipra_rw [pw_succ L (num 3)]
  ipra_ring

private theorem read (D b x X N S C q c H L Z ℓ Y : PTm 1)
    (hL : Γ ⊢[PRAAx] le one L)
    (unit : Γ ⊢[PRAAx] ℓ*L ≐ Y*Z)
    (amount : Γ ⊢[PRAAx] Y ≐ C*(c*(q*q)*(x*X)*(N*S)*H*pw L (num 4)))
    (clear : Γ ⊢[PRAAx] D*b ≐ H*(q*(N*X))*S*C*pw Z (num 4)) :
    Γ ⊢[PRAAx] D*(c*q)*(x*b)*(L*L*L) ≐ ℓ*(Z*Z*Z) := by
  ipra_rw [fourth L] at amount
  ipra_rw [fourth Z] at clear
  apply Common.mul_cancel_eq (Common.pos_of_one_le hL)
  ipra_lc 𝔞 (c*q*x*L*L*L*L)*natEq clear - 𝔞 (Z*Z*Z*Z)*natEq amount - 𝔞 (Z*Z*Z)*natEq unit

theorem cofinal (s : Inputs) (x t B p : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (log : Γ ⊢[PRAAx] le one (data s x t B p).baseLogNum) :
    let z := data s x t B p
    let a := x*z.base
    let L := z.baseLogNum
    let Z := z.baseLogDen
    let D := denominator s x t B
    Γ ⊢[PRAAx] D*z.placeCount*a*(L*L*L) ≐ level s x t B*(Z*Z*Z) := by
  intro z a L Z D
  let cfg := atNear s x t
  let u := length z.places
  let c := totalPlaceCount x
  have amount := (amounts (Γ := Γ) cfg u c x z.lifts Z L right).andE₂.andE₂
  have clear := (exact_scale s x t B srcF srcG large hB).andE₂
  have unit : Γ ⊢[PRAAx] level s x t B*L ≐ loss s x t B*Z :=
    exchange (lossWeight cfg c x) L Z (lossScale cfg u c x)
  exact read D z.base x (fact x) z.far (fact z.far) (common s x t) (phi s.leftModulus) c
    (fact (harmonicHorizon cfg)) L Z (level s x t B) (loss s x t B) log unit amount clear

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeScale
