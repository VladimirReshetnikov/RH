import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleMarked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMarkedResponse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftProjectedEnd

/-! # Accuracy of the projected terminal observation

Use the actual marked target for the trace, and the sum of the jet
program as the input to the last restriction. Matching the observation
coordinates gives zero error at the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixColumn (column subst_column)
open GaussianRationalRightMapRank (subst_rightMap)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalCoefficientColumn (observations)
open TerminalLatticeSample (markedData)
open TerminalLiftCredit (adjusted levelWidth)
open TerminalLiftKernel (Program)
open TerminalLiftPayload (rates)
open TerminalLiftPayload.Family (info read observationInput responsePrecision)
open TerminalLiftResidual (exact_close)
open TerminalRateBudget (scale scale_positive)
open TerminalRateCeiling (paid)
open TerminalRateClearing (exact_scale)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B I K L v : PTm 1) (ε : PTm 2)

/-- The ordinary framed query installs this width before the source is reframed. -/
def markedTrace (profile : Data 1) : Data 1 :=
  { markedData profile (pairedTarget s x t) (slots s x t) with rows := targetWidth s x t }

theorem response_positive (rows : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let p := adjusted s x t B I K L
    let J := scale p.H v
    Γ ⊢[PRAAx] le one (responsePrecision rows J (p.input v) (p.output v)) := by
  intro p J
  have hJ := scale_positive p.H v (exact_scale s x t B srcF srcG large hB).andE₁
  exact Common.one_le_mul _ _ (Common.one_le_succ rows) (Common.one_le_mul _ _
      (paid J (p.output v) hJ).andE₁.andE₂ (paid J (p.input v) hJ).andE₁.andE₂)

theorem marked_accurate (W : PTm 1) (P : Program) (profile : Data 1)
    (A T U V i j h τ a C : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] lt a profile.support) :
    let d := markedTrace s x t profile
    let p := adjusted s x t B I K L
    let J := scale p.H v
    let F := projected s x t B I K L v ε W d.rows P
    let w := info d A T (var 0)
    let o := observationInput τ a x J (p.E*p.F) p.y i j h U w
    let Z := F.program.singleJet.withRates rates
    let e := read ε i j h U w
    (Γ ⊢[PRAAx] sourceCoordinates s x t (Z.sum o p.k) C one) →
    (Γ ⊢[PRAAx] column (observations V d.degree i d.coordinates d.support) a
      (branchCoordinates s x t I e C d.coordinates one) d.coordinates) →
    (Γ ⊢[PRAAx] accurate F d A T U V i j h τ a p.k x J (p.E*p.F) p.y) := by
  intro d p J F w o Z e input output
  have hp := response_positive s x t B I K L v d.rows srcF srcG large hB
  have hq : Γ ⊢[PRAAx] le one (read F.precision i j h U w) :=
    le_congr (.eqRefl _) (output_read _ d A T U i j h).eqSymm hp
  have width : Γ ⊢[PRAAx] Z.width o p.k ≐ levelWidth s x t (nearRank x) :=
    last_width s x t B I K L W τ a J (p.E*p.F) i j h U w srcF six large
  refine exact_close hq ?_
  unfold Program.restrict
  ipra_rw [width] using [subst_column,subst_rightMap]
  exact marked_response_column s x t I srcF srcG large ε d A T U i j h
    (.eqRefl _) (.eqRefl _) (.eqRefl _) V (Z.sum o p.k) C a ha input output

#print axioms response_positive
#print axioms marked_accurate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
