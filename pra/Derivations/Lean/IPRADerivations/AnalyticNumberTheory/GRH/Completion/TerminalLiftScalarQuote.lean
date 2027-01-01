import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScalarBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScalarPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetMargin

/-! # Computing the radius of a lift scalar

At precision k advance both the π and center samples by k.
Take a rational radius with the prescribed weighted logarithm
for its square. The reverse inequality records the error of this
choice independently of the upper estimate used by the program. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left)
open FinalLevelCofinalPower (piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open Products (fact)
open RationalLogarithmRate (radiusNum radiusDen under weighted_radius)
open TerminalGainArchActualPrice (meshFloor)
open TerminalRateDirection (periodAt)
open TerminalRateHeckeBudget (jet_mesh_room)
open TerminalRateJetCenter (precision sample at_sample)
open TerminalRateJetPrice (centerPos centerNeg diagramClocks)

variable {Γ : List (Fm PTm 1)}

def liftRadius (s : Inputs) (x t D k : PTm 1) :=
  let E := levelPower (fullCount s.leftModulus x)
  let i := piPrecision s x+k
  let j := precision x+k
  let G := unit j
  let U := scalarNumerator s x t D i
  let Y := scalarDenominator s x i
  let β := ZT.ofNat E*(ZT.ofNat G+sample s j G)
  (radiusNum E G Y U β, radiusDen E G Y U β)

theorem sampled_radius (s : Inputs) (x t D M L k : PTm 1)
    (he : Γ ⊢[PRAAx] le one (levelPower (fullCount s.leftModulus x)))
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L) :
    let E := levelPower (fullCount s.leftModulus x)
    let i := piPrecision s x+k
    let j := precision x+k
    let G := unit j
    let U := scalarNumerator s x t D i
    let Y := scalarDenominator s x i
    let β := ZT.ofNat E*(ZT.ofNat G+sample s j G)
    let (a,b) := liftRadius s x t D k
    Γ ⊢[PRAAx] le one a ⋏ le one b ⋏
      under (pw (a*a) E*Y) (pw (b*b) E*U) G β ⋏
      under (pw (b*b) E*U) (pw (a*a) E*Y) G (ZT.ofNat (num 4)-β) := by
  intro E i j G U Y β
  have pos := scalar_positive s x t D M L i clocks (le_add_right _ _)
  exact weighted_radius β he (unit_positive j) pos.andE₂ pos.andE₁

theorem radius_price (s : Inputs) (x t D M L k : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (later : Γ ⊢[PRAAx] le (harmonicHorizon (atNear s x t)) L)
    (clocks : Γ ⊢[PRAAx] diagramClocks s x t D M L) :
    let E := levelPower (fullCount s.leftModulus x)
    let F := fact L
    let (a,b) := liftRadius s x t D k
    Γ ⊢[PRAAx] le one a ⋏ le one b ⋏
      under (a*a) (b*b) (E*F) (ZT.ofNat (available (periodAt s x t D M L) (pw x (num 6)) E F)) := by
  intro E F
  let i := piPrecision s x+k
  let j := precision x+k
  have he : Γ ⊢[PRAAx] le one E := one_le_of_mul_left (price_positive s x t one D M L srcF)
  have room := jet_mesh_room s x t one zero one M srcF srcG six large (le_refl one) mesh
  have hm := le_trans room.andE₁ room.andE₂.andE₁
  have center := at_sample s x t L j (unit j) large srcG later (le_add_right _ _)
    (unit_monotone (le_add_right _ _))
  have price := scalar_period s x t D M L i hm clocks (le_add_right _ _)
  have radius := sampled_radius s x t D M L k he clocks
  exact .andI radius.andE₁ (.andI radius.andE₂.andE₁
    (under_scalar_of_sample E F (unit j) (pw x (num 6)) M _ _ (periodAt s x t D M L)
      (centerPos s x t L) (centerNeg s x t L) (sample s j (unit j)) _ _
      he (factorial_positive L) (unit_positive j) room.andE₁ room.andE₂.andE₁
      center.andE₂ price radius.andE₂.andE₂.andE₁))

#print axioms sampled_radius
#print axioms radius_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
