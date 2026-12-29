import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicPowerCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramPrice
import IPRADerivations.Combinatorics.FactorialGrowth

/-! # Upper logarithmic price of the direct jet product

In the diagram price set both extra level exponents to zero.
The two factorials have multiplicities u and f − u and account
for exactly f upper endpoints. The reciprocal period can use
any later sample of twice π. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetDirect

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (fact_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open Products (fact)
open RationalLogarithmRate (under under_congr under_harmonic_pair)
open TerminalGainArchCofinal (level)
open TerminalGainArchScaledJet (jet)
open TerminalRateDiagramBalance (price)
open TerminalRateDirection (jets periodAt)
open TerminalRateJetPi (exponent laterDenominator laterNumerator)
open TerminalRateJetPrice (weight centerPos centerNeg diagramClocks)

variable {Γ : List (Fm PTm 1)}

theorem at_sample (s : Inputs) (x t B D M L i : PTm 1)
    (hm : Γ ⊢[PRAAx] le one M)
    (count : Γ ⊢[PRAAx] le (length (fixedPlaces s x t)) (fullCount s.leftModulus x))
    (small : Γ ⊢[PRAAx] le (offWeight x (farCutoff s x t) (cofinalBase s x t)) (cofinalBase s x t))
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L)
    (later : Γ ⊢[PRAAx] le (piPrecision s x) i) :
    let f := fullCount s.leftModulus x
    let E := levelPower f
    let S := weight s x t
    let J := jets s x t B D M L
    Γ ⊢[PRAAx] under (laterDenominator s x t D i) (laterNumerator s x t i) (M*fact L)
      (price M (fact L) J E S f zero zero zero (centerPos s x t L) (centerNeg s x t L)) := by
  intro f E S J
  let b := cofinalBase s x t
  let w := offWeight x (farCutoff s x t) b
  let u := length (fixedPlaces s x t)
  let v := monus f u
  let p := level s x t D
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  let Z := pw (fact b) u*pw (fact w) v
  let L₀ := u*logNum M (fact L) (fact b)+v*logNum M (fact L) (fact w)
  let V := periodAt s x t D M L
  dsimp only [diagramClocks] at clocks
  ipra_rcases clocks as ⟨hI,hD,hp,fr,fi,fd,fp,fP,fQ,eq⟩
  have fits (a : PTm 1) (ha : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (M*succ (fact a)) L :=
    le_trans (mul_le_mul_left M (Order.succ_le_succ
      (fact_mono (le_trans ha (le_base_pw Common.one_le_two))))) fr
  have rows := under_harmonic_pair u v f hm (factorial_positive b) (factorial_positive w)
    (fits b (le_refl _)) (fits w small) (eq_add_of_le count)
  have total : Γ ⊢[PRAAx] J ≐ E*L₀+S*V := by
    change Γ ⊢[PRAAx] u*jet M L E V b+v*jet M L E V w ≐ E*L₀+(u*b+v*w)*V
    unfold jet L₀
    ipra_ring
  have direct := TerminalRateDiagramPrice.at_price Z I D p E S zero zero f J L₀ V M L
    (centerPos s x t L) (centerNeg s x t L) (exponent s x) i hm hI hD hp later fi fd fp
    fP fQ rows total eq
  have unit : Γ ⊢[PRAAx] pw p (E*zero) ≐ one :=
    (congrAp2 powF (mul_zero E) (.eqRefl p)).eqTrans (pw_zero _)
  have cancel (a : PTm 1) : Γ ⊢[PRAAx] a*pw p (E*zero) ≐ a :=
    (congrMul (.eqRefl a) unit).eqTrans (Common.mul_one_right _)
  exact under_congr (Common.one_le_mul _ _ hm (factorial_positive L)) (cancel _) (cancel _)
    (.eqRefl _) (by ipra_lc [price]) direct

#print axioms at_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetDirect
