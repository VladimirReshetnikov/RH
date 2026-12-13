import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramMean

/-! Quantify the exact surplus left over after the three diagrams and
the branch reserve pay both the main price and the entire signed error
in the mean. It costs at most one cubic-log error unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramSurplus

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelLogTarget (meanNumerator)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchActualPrice (meshFloor horizonDemand levelDemand rowDemand periodDemand)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramLower (main)
open TerminalRateDiagramMean (defect)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateLevel (normalize)
open private mesh_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchCofinal

variable {Γ : List (Fm PTm 1)}

def surplus (E R O J c m a d : PTm 1) := monus (R+E*O) (J+two*c*m*a*d)

private theorem exact_price (E R O J c m a d f A F : PTm 1)
    (low : Γ ⊢[PRAAx] le J R) (cost : Γ ⊢[PRAAx] le (two*c*m*a*d) (E*O))
    (cap : Γ ⊢[PRAAx] le (F*F*(R+E*O)) (F*F*J+E*f*a*pw A (num 3))) :
    let e := surplus E R O J c m a d
    Γ ⊢[PRAAx] (J+two*c*m*a*d+e ≐ R+E*O) ⋏ le (F*F*e) (E*f*a*pw A (num 3)) := by
  intro e
  have eq := eq_add_of_le (add_le_add₂ low cost)
  exact .andI eq.eqSymm (by
    ipra_le! with [cap,congrMul (Prf.eqRefl (F*F)) eq] using [e,surplus])

theorem at_discriminant (s : Inputs) (x t B D M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s x))
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t D) L) :
    let p := level s x t D
    let z := data s x t B p
    let a := x*z.base
    let f := fullCount s.leftModulus x
    let c := totalPlaceCount x
    let u := length z.places
    let E := levelPower f
    let F := fact L
    let X := logNum M F x
    let T := logNum M F z.far
    let Y := logNum M F a
    let W := meanNumerator u f M F x z.far z.base
    let d := defect f u W X T Y
    let R := diagram s x t B D M L
    let O := branch x z.lifts f F (logNum M F p)
    let J := main s x t B D M L
    let e := surplus E R O J c z.lifts a d
    Γ ⊢[PRAAx] (f ≐ c*phi s.leftModulus) ⋏ (W+u*X+f*T+d ≐ f*Y+u*T) ⋏
      (J+two*c*z.lifts*a*d+e ≐ R+E*O) ⋏
      le (F*F*e) (E*f*a*pw (logNum M F z.base) (num 3)) := by
  intro p z a f c u E F X T Y W d R O J e
  let H := harmonicHorizon (atNear s x t)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have cert := TerminalRateSelected.selected s x t B D srcF srcG large orig div
    bounds.andE₁ bounds.andE₂
  have win := cert.andE₂.andE₂.andE₂
  have guards := cofinal_weight_guards s x t B srcF srcG principal orig
  have hM := mesh_positive a f (scaledExponent (nearRank x) f) E M guards.andE₂.andE₁ mesh
  have leL (U : PTm 1) (hU : Γ ⊢[PRAAx] le U (horizonDemand s x t D)) : Γ ⊢[PRAAx] le (M*U) L :=
    le_trans (mul_le_mul_left M hU) horizon
  have hPeriod := leL (periodDemand s x t) (by ipra_le! using [horizonDemand])
  have hRow := leL (rowDemand (cofinalBase s x t)) (by ipra_le! using [horizonDemand])
  have hp := leL (pw (cofinalBase s x t) (num 25*nearRank x)) (by ipra_le! using [horizonDemand])
  have hH : Γ ⊢[PRAAx] le H L := le_trans
    (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hM)) (leL H (by ipra_le! using [H,horizonDemand]))
  have price := TerminalGainArchCofinalPeriod.at_level s x t B D M L srcF srcG principal orig hB hM
    bounds.andE₂ cert.andE₁ hH hPeriod
  have hA : Γ ⊢[PRAAx] le (M*a) L := leL (x*cofinalBase s x t)
    (le_trans (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact _) (by
      ipra_le! using [horizonDemand,levelDemand]))
  have hMesh : Γ ⊢[PRAAx] le a M := le_trans (le_add_right _ _) mesh
  have mean := TerminalRateDiagramMean.cofinal s x t B p M L left srcF srcG six places
    hB hM hMesh win hA hp
  have low := TerminalRateDiagramLower.cofinal s x t B D M L srcF srcG six places hB hM hRow
  have high := TerminalRateDiagramUpper.cofinal s x t B D M L srcF srcG six places hB hM win hRow hp price.andE₂.andE₂
  exact .andI (full_count_eq _ _ srcF.andE₁ six) (.andI mean.andE₁
    (exact_price E R O J c z.lifts a d f (logNum M F z.base) F low mean.andE₂ high))

theorem at_level (s : Inputs) (x t B seed M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M)
    (horizon : Γ ⊢[PRAAx] le (M*horizonDemand s x t (normalize s x seed)) L) :
    let D := normalize s x seed
    let p := level s x t D
    let z := data s x t B p
    let a := x*z.base
    let f := fullCount s.leftModulus x
    let c := totalPlaceCount x
    let u := length z.places
    let E := levelPower f
    let F := fact L
    let X := logNum M F x
    let T := logNum M F z.far
    let Y := logNum M F a
    let W := meanNumerator u f M F x z.far z.base
    let d := defect f u W X T Y
    let R := diagram s x t B D M L
    let O := branch x z.lifts f F (logNum M F p)
    let J := main s x t B D M L
    let e := surplus E R O J c z.lifts a d
    Γ ⊢[PRAAx] (f ≐ c*phi s.leftModulus) ⋏ (W+u*X+f*T+d ≐ f*Y+u*T) ⋏
      (J+two*c*z.lifts*a*d+e ≐ R+E*O) ⋏
      le (F*F*e) (E*f*a*pw (logNum M F z.base) (num 3)) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact at_discriminant s x t B (normalize s x seed) M L left srcF srcG large div hB
    (TerminalRateLevel.bounds s x t seed srcF srcG places) mesh horizon

#print axioms at_discriminant
#print axioms at_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramSurplus
