import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTransportWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelCover

/-! # Reducing principal equivalence to the bounded list of labels

Compare the two selected representatives. RationalTransportSearch
provides a bounded decision procedure for this comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
open OrdinaryMovingTrace (atLevel trace_basis_at_level)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftKernel.Program (traceEnergy traceRadius classes)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)

def comparison (Y L mask : PTm 2) (N d X U D K x i j : PTm 1) :=
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  let z := classArgs T.E T.C P U D x
  let same := samePointClass .principal L T.E T.a T.C P U D K x
  let rep := picked Y L mask N T.E T.C P U D b K x
  let idx := levelIndex Y L mask N T.E T.C P U D b K x
  let n := levelCount Y L mask N T.E T.C P U D b K x
  le n (classes X) ⋏
    (frameTable Y L mask N T.E T.a T.C P U D (U*traceEnergy P d U) x ⟶
      lt i N ⟶ neg (inst2 mask i z ≐ zero) ⟶ lt j N ⟶ neg (inst2 mask j z ≐ zero) ⟶
      lt (idx i) n ⋏ lt (idx j) n ⋏ Fm.iff (same i j) (same (rep i) (rep j)))

theorem comparison_closed (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (w J N U D x i j : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le U (two*liftRank X (nearRank X)) ⟶
        comparison Y L mask N s.twist X U D (modulus s X t J) x i j) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,rank]
  have l := principal_classes s X t Y L mask w J N U D x i orig res srcF srcG large cert rank
  have r := principal_classes s X t Y L mask w J N U D x j orig res srcF srcG large cert rank
  unfold comparison
  refine .andI l.andE₁ ?_
  ipra_enter [table,hi,ai,hj,aj] with [l,r,res]
  have ci := ((l.andE₂.impE table).impE hi).impE ai
  have cj := ((r.andE₂.impE table).impE hj).impE aj
  exact .andI ci.andE₁ (.andI cj.andE₁
    (picked_iff (F := .principal) (.eqRefl _) (trace_basis_at_level s.twist X res) table hi ai hj aj ci cj))

#print axioms comparison_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
