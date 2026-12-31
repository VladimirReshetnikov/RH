import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTwoPrimeBorders
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProductClass

/-! # The decoded point at the last lift tag

Tabulate the point once at the sum of the three support bounds.
At the last row the lift rank is the row rank plus one. These are
exactly the arguments and the rank read by the class comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows pointCode twoPrimeRows twoPrimeUnit
  borderRows productRows twoPrimeExtension two_prime_extension_code two_prime_extension_isometric
  two_prime_unit)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (Frame rankValue rankCount last_rank movingPoint trace_basis_at_level)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrincipalSlots (degree dimension first second)
open TerminalNullChoice.Stage (rowRank)

namespace PrincipalSlots

def unitRow (x : PTm 1) := twoPrimeUnit (dimension x) (inst1 first x) (inst1 second x)

def liftTag (x : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  inst2 (Frame.lift.tag X) (nearRank X) (var 0)

def extensionRank (x : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  rowRank X (nearRank X)+one

def liftRows := borderRows (productRows codeRows codeRows)

def liftCutoff (b x j : PTm 1) :=
  fstT (lastRow b x j)+(inst1 second x+inst1 second x)

def liftArgs (b x j t u : PTm 1) :=
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let y := lastRow b x j
  twoPrimeExtension U (nearRank X*(num 5*U)) (degree x) (fstT y) (inst1 second x) (sndT y) t u

def entry (b x j t u : PTm 1) :=
  translatedEntry twoPrimeRows twoPrimeRows b x j (inst1 second x) (inst1 second x) t u

end PrincipalSlots

open PrincipalSlots (unitRow liftTag extensionRank liftRows liftCutoff liftArgs entry)

variable {M : PRAModel} {z : M.V} {b x j t u : PTm 1}

theorem lift_code (b x j t u : PTm 1) :
    (entry b x j t u ≐ pointCode liftRows (liftCutoff b x j) (liftArgs b x j t u)) ∈ theory M z := by
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let y := lastRow b x j
  exact of_derivation .nil (two_prime_extension_code codeRows U (nearRank X*(num 5*U))
    (degree x) (fstT y) (inst1 second x) (sndT y) t u)

theorem dominatesAt.lift_tag (hi : dominatesAt M z x) :
    (lt (liftTag x) (inst1 (rankCount cutoffCoordinate) x) ⋏
      inst1 rankValue (pairT (liftTag x) x) ≐ extensionRank x) ∈ theory M z := by
  ipra_derive [hw := hi.cutoff_40]
  have r := Frame.lift.rank_at cutoffCoordinate x (nearRank (inst1 cutoffCoordinate x)) hw (le_refl _)
  exact .andI r.andE₁ (r.andE₂.eqTrans (last_rank hw))

theorem unit_point (M : PRAModel) (z : M.V) (x : PTm 1) :
    auxiliaryPoint twoPrimeRows x (inst1 second x) (unitRow x) ∈ theory M z := by
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  exact of_derivation .nil (two_prime_unit _ _ _ _ tr.andE₂.andE₁.andE₁)

theorem dominatesAt.lift_point (hi : dominatesAt M z x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (f : auxiliaryPoint twoPrimeRows x (inst1 second x) t ∈ theory M z)
    (g : auxiliaryPoint twoPrimeRows x (inst1 second x) u ∈ theory M z) :
    movingPoint liftRows (inst1 rankRequest.movingInputs.twist x) (inst1 cutoffCoordinate x)
      (extensionRank x) (liftCutoff b x j) (liftArgs b x j t u) ∈ theory M z := by
  have l := hi.last_row hr
  unfold finalPoint Frame.size at l
  unfold auxiliaryPoint at f g
  ipra_derive [l,f,g]
  have tr := trace_basis_at_level _ (inst1 cutoffCoordinate x) (rank_twist_at x)
  exact two_prime_extension_isometric (tr.andE₂.andE₁.andE₁.weaken (List.nil_subset _)) l f g

#print axioms lift_code
#print axioms dominatesAt.lift_tag
#print axioms unit_point
#print axioms dominatesAt.lift_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
