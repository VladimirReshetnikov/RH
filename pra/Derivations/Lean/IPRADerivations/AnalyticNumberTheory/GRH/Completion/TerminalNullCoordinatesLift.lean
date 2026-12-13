import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedRepresentative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnJet

/-! Use the projected integer sum directly as the signed lift. The
network and the selected coordinate are fixed while the word varies. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)

namespace FamilyNetwork

variable (a : FamilyNetwork 1)

def projectedLift (H b l : PTm 1) : ZB :=
  ⟨projectedSum (inst1 a.p (var 1)) (inst1 a.degree (var 1)) (inst1 a.S (var 1))
    (succ (inst1 H (var 1))) (inst1 a.Q (var 1)) (inst1 (a.commonFactor (succ H) b) (var 1))
    (entry (inst1 (a.factors (succ H)) (var 1)) (var 0)) (inst1 l (var 1)),zero⟩

theorem projected_lift_at (H b l i : PTm 1) :
    (a.projectedLift H b l).val i (var 0) =
      ZT.ofNat (projectedSum a.p a.degree a.S (succ H) a.Q (a.commonFactor (succ H) b)
        (entry (a.factors (succ H)) i) l) := by
  simp only [projectedLift,ZB.val,inst2,subst_projectedSum,subst_inst1,PTm.subst_succ,
    subst_entry,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,slot_inst]
  rfl

#print axioms projected_lift_at

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
