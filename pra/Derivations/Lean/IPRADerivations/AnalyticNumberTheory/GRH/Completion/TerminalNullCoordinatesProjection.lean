import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesVector

/-! Form the natural sum obtained after a common multiplier and a
coordinate projection. Its second factor depends only on the coordinate word. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projectData (p F S H Q A T : PTm n) := pairT A (wordVectorData p F S H T Q)
ipra_subst projectData

def projectWeight : PTm 2 := inst2 vectorWordWeight (var 0) (sndT (var 1))

def projectBasis : PTm 2 :=
  let a := fstT (sndT (var 1))
  let b := fstT (sndT (sndT (var 1)))
  liftMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT (var 1))
    (inst2 vectorWordBasis (var 0) (sndT (var 1)))

def projectedTerm := coordinateBody projectWeight projectBasis

def projectedSum (p F S H Q A T l : PTm n) :=
  ap2 (sumF projectedTerm) (pw F Q) (pairT (projectData p F S H Q A T) l)
ipra_subst projectedSum

theorem project_weight_at (p F S H Q A T w : PTm n) :
    Γ ⊢[PRAAx] inst2 projectWeight w (projectData p F S H Q A T) ≐ wordWeight F T Q w := by
  ipra_eval [projectWeight,projectData,wordVectorData,subst_wordWeight]

theorem project_basis_at (p F S H Q A T w : PTm n) :
    Γ ⊢[PRAAx] inst2 projectBasis w (projectData p F S H Q A T) ≐
      liftMul p F S H A (wordBasis p F S H Q w) := by
  ipra_eval [projectBasis,projectData,wordVectorData,subst_liftMul]


theorem projected_term_at (p F S H Q A T l w : PTm n) :
    Γ ⊢[PRAAx] inst2 projectedTerm w (pairT (projectData p F S H Q A T) l) ≐
      wordWeight F T Q w * entry (liftMul p F S H A (wordBasis p F S H Q w)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (project_weight_at _ _ _ _ _ _ _ _)
    (entry_congr (project_basis_at _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms project_weight_at
#print axioms project_basis_at
#print axioms projected_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
