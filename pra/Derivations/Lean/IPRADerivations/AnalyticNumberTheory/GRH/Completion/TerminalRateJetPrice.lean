import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.HarmonicLambda
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPrincipalNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetReciprocal

/-! # Reciprocal jet price at the principal determinant mesh

The numerator and denominator depend only on the cofinal geometry
and discriminant. The price uses both original center coordinates,
transported to the same factorial denominator as the two jet rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetPrice

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piPrecision cofinal_width_reserve)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_conductor)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon originalSource)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrincipalLevelComputedNorm (principalProduct principal_product_bounds)
open PrincipalLevelModulus (progressionModulus)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (cutoffCoordinate)
open TerminalCenteredMesh (centreAt)
open TerminalDeterminantProduct (principalPrice)
open TerminalGainArchActualPrice (meshFloor horizonDemand rowDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalRateDirection (jets periodAt)
open TerminalRateJetReciprocal (jetPrice jetProduct under_jet)
open TerminalRateSchedule (price)

variable {Γ : List (Fm PTm 1)}

def weight (s : Inputs) (x t : PTm 1) :=
  let u := length (fixedPlaces s x t)
  let b := cofinalBase s x t
  u*b+monus (fullCount s.leftModulus x) u*offWeight x (farCutoff s x t) b

def numerator (s : Inputs) (x t : PTm 1) :=
  pw (FinalLevelPiBracket.numerator (piPrecision s x)) (levelPower (fullCount s.leftModulus x)*weight s x t)

def denominator (s : Inputs) (x t D : PTm 1) :=
  let u := length (fixedPlaces s x t)
  let f := fullCount s.leftModulus x
  let b := cofinalBase s x t
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  jetProduct b (offWeight x (farCutoff s x t) b) u (monus f u) (levelPower f) I D
    (FinalLevelPiBracket.denominator (piPrecision s x))

def centerPos (s : Inputs) (x t L : PTm 1) :=
  let cfg := atNear s x t
  centreAt (harmonicHorizon cfg) L (scalarAt (originalSource cfg cfg.rightModulus).centerPos (var 0))

def centerNeg (s : Inputs) (x t L : PTm 1) :=
  let cfg := atNear s x t
  centreAt (harmonicHorizon cfg) L (scalarAt (originalSource cfg cfg.rightModulus).centerNeg (var 0))

def charge (s : Inputs) (x t B D M L : PTm 1) :=
  jetPrice M (fact L) (levelPower (fullCount s.leftModulus x)) (centerPos s x t L)
    (centerNeg s x t L) (weight s x t) (jets s x t B D M L)

/-- The estimates for the reciprocal and direct period use the same
level and denominators. The largest diagram factorial may have index b². -/
def diagramClocks (s : Inputs) (x t D M L : PTm 1) :=
  let b := cofinalBase s x t
  let p := level s x t D
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  let E := levelPower (fullCount s.leftModulus x)
  let F := fact L
  let κ := piPrecision s x
  let P := FinalLevelPiBracket.numerator κ
  let Q := FinalLevelPiBracket.denominator κ
  le one I ⋏ le one D ⋏ le one p ⋏ le (M*succ (fact (pw b two))) L ⋏
    le (M*succ I) L ⋏ le (M*succ D) L ⋏ le (M*succ p) L ⋏ le (M*succ P) L ⋏ le (M*succ Q) L ⋏
    (E*centerNeg s x t L+E*logNum M F P+periodAt s x t D M L ≐
      E*(F+centerPos s x t L)+(E*(logNum M F I+logNum M F Q)+logNum M F D))

private theorem row_fits (j b : PTm 1) (hb : Γ ⊢[PRAAx] le one b) (cap : Γ ⊢[PRAAx] le j (pw b two)) :
    Γ ⊢[PRAAx] le (fact j) (rowDemand b) := by
  let H := pw b two
  have hj : Γ ⊢[PRAAx] le j H := cap
  have late : Γ ⊢[PRAAx] le (pw H H) (rowDemand b) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (factorial_positive H))
  exact le_trans (HarmonicLambda.fact_le_pow j) (le_trans (pw_le_pw j hj)
    (le_trans (pw_le_pw_exp (pw_one_le hb two) hj) late))

theorem at_price (s : Inputs) (x t B D demand N : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x)) :
    let fee := price s x t B (level s x t D) D demand N
    Γ ⊢[PRAAx] le (meshFloor s x t) fee.mesh ⋏
      le (harmonicHorizon (atNear s x t)) fee.horizon ⋏
      le (fee.mesh*succ (cofinalBase s x t)) fee.horizon ⋏
      under (numerator s x t) (denominator s x t D) (fee.mesh*fact fee.horizon)
        (charge s x t B D fee.mesh fee.horizon) ⋏
      diagramClocks s x t D fee.mesh fee.horizon := by
  intro fee
  let M := fee.mesh
  let L := fee.horizon
  let H := harmonicHorizon (atNear s x t)
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let u := length (fixedPlaces s x t)
  let b := cofinalBase s x t
  let w := offWeight x (farCutoff s x t) b
  let κ := piPrecision s x
  let P := FinalLevelPiBracket.numerator κ
  let Q := FinalLevelPiBracket.denominator κ
  let I := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  ipra_rcases sources as ⟨srcF,srcG⟩
  have chosen := TerminalRateSelected.selected s x t B D srcF srcG large orig div bounds.andE₁ bounds.andE₂
  have pair := chosen.andE₁
  have win := chosen.andE₂.andE₂.andE₂
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N srcF srcG places
  have hm : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ demand) clock.andE₂.andE₂.andE₁
  have leL (a : PTm 1) (ha : Γ ⊢[PRAAx] le a (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*a) L :=
    le_trans (mul_le_mul_left M ha) clock.andE₂.andE₁
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hm)) (leL H (by ipra_le! using [H,horizonDemand]))
  have paid := TerminalGainArchCofinalPeriod.at_level s x t B D M L srcF srcG principal orig hB hm
    bounds.andE₂ pair hH (leL (periodDemand s x t) (by ipra_le! using [horizonDemand]))
  have wide : Γ ⊢[PRAAx] le (num 3) (pw (windowWidth s x t+two) two) :=
    le_trans (le_succ_self (num 3)) (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two (le_add_left _ _)))
  have eight : Γ ⊢[PRAAx] le (num 8) b := le_trans
    (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two wide))
    (cofinal_width_reserve s x t srcF srcG places)
  have hb := le_trans (Common.one_le_succ (num 7)) eight
  have pi := FinalLevelPiBracket.size_bounds κ (FinalLevelPiBracket.precision_positive (Γ := Γ)
    (scaledExponent (nearRank x) f))
  have hp : Γ ⊢[PRAAx] le one P := le_trans pi.andE₁
    (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Q Common.one_le_two)) pi.andE₂.andE₁)
  have prod := principal_product_bounds _ _ _ _ pair
  have hi : Γ ⊢[PRAAx] le one I := le_trans (pw_one_le hb _) prod.andE₁
  have bd := cofinal_weight_guards s x t B srcF srcG principal orig
  have dw : Γ ⊢[PRAAx] le D (pw b E) := le_trans bounds.andE₂ (pw_le_pw E bd.andE₂.andE₂.andE₁)
  have small : Γ ⊢[PRAAx] le w b := bd.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  let R := rowDemand b+b*Q+pw b (num 22)+pw b E
  let K := pw b (num 25*nearRank x)
  have enough : Γ ⊢[PRAAx] le (succ (R+K)) (horizonDemand s x t D) := by
    ipra_le! with [hb] using [R,K,horizonDemand,periodDemand,b,Q,κ,E,f]
  have fits (a : PTm 1) (ha : Γ ⊢[PRAAx] le a (R+K)) :=
    leL (succ a) (le_trans (Order.succ_le_succ ha) enough)
  have fit (a : PTm 1) (ha : Γ ⊢[PRAAx] le a R) := fits a (le_trans ha (le_add_right _ _))
  have row : Γ ⊢[PRAAx] le (rowDemand b) R := by ipra_le! using [R]
  have col : Γ ⊢[PRAAx] le (b*Q) R := by ipra_le! using [R]
  have pq : Γ ⊢[PRAAx] le P (b*Q) := le_trans pi.andE₂.andE₂ (mul_le_mul_right Q eight)
  have qq : Γ ⊢[PRAAx] le Q (b*Q) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right Q hb)
  have base : Γ ⊢[PRAAx] le b (b*Q) := le_congr (Common.mul_one_right b) (.eqRefl _) (mul_le_mul_left b pi.andE₁)
  have fi := fit I (le_trans prod.andE₂ (le_trans (le_add_left _ _) (le_add_right _ _)))
  have fd := fit D (le_trans dw (le_add_left _ _))
  have fP := fit P (le_trans pq col)
  have fQ := fit Q (le_trans qq col)
  have range := fixed_conductor s x t srcF srcG places
  have pos := le_trans (le_trans range.andE₁ range.andE₂) win.andE₁
  have fp := fits (level s x t D) (le_trans win.andE₂ (le_add_left _ _))
  have fr := fit _ (le_trans (row_fits _ b hb (le_refl _)) row)
  refine .andI clock.andE₁ (.andI hH (.andI (fit b (le_trans base col)) (.andI ?_ ?_)))
  · have bb : Γ ⊢[PRAAx] le b (pw b two) := le_base_pw Common.one_le_two
    exact under_jet b w u (monus f u) E I D P Q M L (centerPos s x t L) (centerNeg s x t L)
      (periodAt s x t D M L) hm hi bounds.andE₁ hp pi.andE₁
      (fit _ (le_trans (row_fits b b hb bb) row))
      (fit _ (le_trans (row_fits w b hb (le_trans small bb)) row)) fi fd fP fQ paid.andE₁
  · exact .andI hi (.andI bounds.andE₁ (.andI pos (.andI fr (.andI fi (.andI fd
      (.andI fp (.andI fP (.andI fQ paid.andE₁))))))))

theorem at_principal (s : Inputs) (t B D A h r : PTm 1) (R : ZB) (extra : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let fee := principalPrice s t B D A h r R extra
    Γ ⊢[PRAAx] le (meshFloor s x t) fee.mesh ⋏
      le (harmonicHorizon (atNear s x t)) fee.horizon ⋏
      le (fee.mesh*succ (cofinalBase s x t)) fee.horizon ⋏
      under (numerator s x t) (denominator s x t D) (fee.mesh*fact fee.horizon)
        (charge s x t B D fee.mesh fee.horizon) ⋏
      diagramClocks s x t D fee.mesh fee.horizon := by
  intro x fee
  exact at_price s x t B D _ _ left sources large div hB bounds

#print axioms at_price
#print axioms at_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetPrice
