import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleTwist

/-! Read the leading determinant at the rank in each site's source record. Only the entries used with a positive exponent need to be nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_one_iff lt_of_lt_bit_ne_zero subst_ltBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leadingData (p F S H U X : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT U X)
ipra_subst leadingData

def leadingBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let y := sndT (var 1)
  liftDet (fstT a) (sndT a) (fstT b) (sndT b) (entry (fstT y) (var 0)) (sourceRank (sndT y) (var 0))

def leadingSquares (p F S H U X Q : PTm n) :=
  sequence leadingBody Q (leadingData p F S H U X)
ipra_subst leadingSquares

theorem leading_square_at (p F S H U X Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (leadingSquares p F S H U X Q) s ≐
      liftDet p F S H (entry U s) (sourceRank X s) := by
  refine (sequence_decode _ hs).eqTrans ?_
  ipra_eval [leadingBody,leadingData,subst_liftDet,subst_sourceRank,subst_entry]

#print axioms leading_square_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
