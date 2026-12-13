import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnJet

/-! Evaluate a word of retained fillings and its expansion using
the same digit at each site of the replayed network. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def fullBase := retainedBase a.records a.Q
def fullWords := pw a.fullBase a.Q
def fullFits (w : PTm 1) := retainedFits a.Q a.fullBase a.records w

def retainedBody (H w : PTm 1) : PTm 2 :=
  let z : PTm 2 := var 1
  retainedCell (inst1 a.p z) (inst1 a.degree z) (inst1 H z) (inst1 a.J z)
    (inst1 a.spacing z) (inst1 a.fullBase z) (inst1 a.records z) (inst1 w z) (var 0)

def straightBody (H w : PTm 1) : PTm 2 :=
  let z : PTm 2 := var 1
  straightCell (inst1 a.p z) (inst1 a.degree z) (inst1 a.S z) (inst1 H z) (inst1 a.m z)
    (inst1 a.J z) (inst1 a.directions z) (inst1 a.marks z) (inst1 a.counts z)
    (inst1 a.forward z) (inst1 a.inverse z) (inst1 a.edges z) (inst1 a.N z)
    (inst1 a.r z) (inst1 a.fullBase z) (inst1 a.records z) (inst1 w z) (var 0)

theorem retained_body_at (H w s : PTm 1) :
    inst2 (a.retainedBody H w) s (var 0) = a.retainedAt H s (digit a.fullBase w s) := by
  simp only [retainedBody,inst2,subst_retainedCell,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]
  rfl

theorem straight_body_at (H w s : PTm 1) :
    inst2 (a.straightBody H w) s (var 0) = a.expansionAt H s (digit a.fullBase w s) := by
  simp only [straightBody,inst2,subst_straightCell,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]
  rfl

#print axioms retained_body_at
#print axioms straight_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
