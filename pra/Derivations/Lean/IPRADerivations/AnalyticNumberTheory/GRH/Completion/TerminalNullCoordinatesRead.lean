import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesDifference

/-! The complete unbounded integer lift gives the required residue at
every word, even when the monic reduction mixes coordinates. -/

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
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem FamilyNetwork.projected_reads {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (H b l : PTm 1) (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x) :
    a.readsProducts (theory M x) H b l (a.projectedLift H b l) (var 0) := by
  intro i _hi _fits
  rw [a.projected_lift_at]
  have ctx := prepend hp (prepend hl (by simp [Uses] : Uses (theory M x) []))
  apply close (maximal M x) ctx
  exact natural_lift_difference a.p H _ _ (item ctx 0)
    (projected_product a.p a.degree a.S (succ H) a.Q (a.commonFactor (succ H) b)
      (entry (a.factors (succ H)) i) l (item ctx 0) (a.positive (item ctx 0)) (item ctx 1))

#print axioms FamilyNetwork.projected_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
