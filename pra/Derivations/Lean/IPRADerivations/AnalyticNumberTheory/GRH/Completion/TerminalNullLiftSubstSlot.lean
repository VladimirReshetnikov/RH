import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridSlotRows

/-! The matrix meets the slot polynomial test for every natural evaluation point. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {K : PRAModel} {v : K.V}

theorem slot_rows (p F S H M d U N m J l z : PTm 1)
    (hp : prime p ∈ theory K v) (hl : lt l F ∈ theory K v)
    (hJ : lt (pw (succ d) U * d * N) J ∈ theory K v) :
    let q := pw p (succ H)
    let B := matrix p F S H M d U N
    let X := images p F S H (assignment q F M d U z N) (succ d) N
    VectorGrid.slotRows (theory K v) B X l m J q z := by
  intro q B X i _
  have ctx := prepend hp (prepend hl (prepend hJ (by simp [Uses] : Uses (theory K v) [])))
  exact close (maximal K v) ctx
    (eval_images p F S H M d U N i J l z (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms slot_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
