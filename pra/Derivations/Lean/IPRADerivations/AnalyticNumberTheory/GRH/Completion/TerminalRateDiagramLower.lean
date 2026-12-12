import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateLiftLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirectionBalance

/-! The three actual diagram sums pay the full main price, including
the first-row excess across the entire class-one block. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalCofactorMinorBounds (factorial_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (periodAt jets)
open TerminalRateDirectionBalance (diagram)
open TerminalRateLiftLower (chain)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {Γ : List (Fm PTm 1)}

private theorem box (x b M L : PTm 1)
    (hx : Γ ⊢[PRAAx] le (num 4) x) (big : Γ ⊢[PRAAx] le (pw x (num 124)) b)
    (paid : Γ ⊢[PRAAx] le (M*rowDemand b) L) :
    Γ ⊢[PRAAx] le (M*fact (x*b+b)) L := by
  let H := pw b two
  have x₁ := le_trans (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!) hx
  have b₁ := le_trans (pw_one_le x₁ _) big
  have sq : Γ ⊢[PRAAx] le (x+one) (pw x two) := by
    ipra_le! with [hx,mul_le_mul_right x hx,Common.pw_two (Γ := Γ) x]
  have small := le_trans sq (le_trans (pw_le_pw_exp x₁ (by ipra_le!)) big)
  have fit : Γ ⊢[PRAAx] le (x*b+b) H :=
    le_congr (by ipra_ring) (Common.pw_two b).eqSymm (mul_le_mul_right b small)
  have power := pw_one_le (pw_one_le b₁ two) H
  exact le_trans (mul_le_mul_left M (le_trans (factorial_mono _ _ fit)
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (fact H) power)))) paid

def main (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let E := levelPower (fullCount s.leftModulus x)
  let V := periodAt s x t D M L
  z.lifts*(totalPlaceCount x*jet M L E V (x*z.base)+z.rank*jets s x t B D M L)

theorem cofinal (s : Inputs) (x t B D M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*rowDemand (data s x t B (level s x t D)).base) L) :
    Γ ⊢[PRAAx] le (main s x t B D M L) (diagram s x t B D M L) := by
  let P := level s x t D
  let z := data s x t B P
  let u := length z.places
  let f := fullCount s.leftModulus x
  let c := totalPlaceCount x
  let v := monus f (c+u)
  let m := z.lifts
  let k := z.rank
  let r := auxiliaryRank x
  let b := z.base
  let a := x*b
  let w := offWeight x z.far b
  let E := levelPower f
  let V := periodAt s x t D M L
  let J := jet M L E V
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B P srcF srcG large hB as
    ⟨hx,hr,hm,kEnd,bLarge,hw,_,rMin⟩
  have xr := le_trans (le_base_pw (show Γ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin
  have mr := le_trans (size x m r k hx hr hm kEnd).andE₁ xr
  have r₄ := le_trans hx xr
  have hk : Γ ⊢[PRAAx] le one k :=
    Common.one_le_monus_of_lt m (succ r) (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
      (add_le_add_right one mr))
  have fit := box x b M L hx bLarge paid
  have cost (j l : PTm 1) (hj : Γ ⊢[PRAAx] le j a) (hl : Γ ⊢[PRAAx] le l b) :
      Γ ⊢[PRAAx] le (M*(fact j*fact l)) L :=
    le_trans (mul_le_mul_left M (le_trans (TerminalRateJetLower.factorial j l)
      (factorial_mono _ _ (add_le_add₂ hj hl)))) fit
  have first := chain true false m c k r a b w M L E V r₄ kEnd hk hM (cost a w (le_refl _) hw)
  have heavy := chain false true m u k r a b w M L E V r₄ kEnd hk hM (cost zero b (zero_le _) (le_refl _))
  have light := chain false false m v k r a b w M L E V r₄ kEnd hk hM (cost zero w (zero_le _) hw)
  have all : Γ ⊢[PRAAx] f ≐ c+u+v :=
    eq_add_of_le (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have off : Γ ⊢[PRAAx] monus f u ≐ c+v :=
    (congrMonus (all.eqTrans (by ipra_ring)) (zero_add u).eqSymm).eqTrans
      ((monus_add_add (c+v) zero u).eqTrans (monus_zero _))
  have split : Γ ⊢[PRAAx] le (m*(c*J a+k*(u*J b+monus f u*J w)))
      (m*(c*(J a+k*J w))+m*(u*(J zero+k*J b))+m*(v*(J zero+k*J w))) := by
    ipra_le! with [congrMul off (Prf.eqRefl (m*k*J w))]
  exact le_trans split (add_le_add₂ (add_le_add₂ first heavy) light)

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramLower
