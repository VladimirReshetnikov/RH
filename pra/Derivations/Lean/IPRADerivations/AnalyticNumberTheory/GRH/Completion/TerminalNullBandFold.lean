import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandSite

/-! Use one coded pivot per site. The index is the sum of the shifted pivot locations, while the expected coefficient is the product of the local pivot entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open HeckeColengthResidueAlgebra (product_fold_zero product_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bandEntry : PTm 2 := entry (var 1) (var 0)

def bandProduct (p F S H T s : PTm n) := liftedProduct bandEntry p F S H s T
ipra_subst bandProduct

def bandAddress (p J c P s : PTm n) := siteWeight p J c s * entry P s
ipra_subst bandAddress

def addressData (p J c P : PTm n) := pairT (pairT p J) (pairT c P)
ipra_subst addressData

def addressBody : PTm 2 :=
  let y : PTm 2 := var 1
  bandAddress (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) (var 0)

def bandIndex (p J c P s : PTm n) := ap2 (sumF addressBody) s (addressData p J c P)
ipra_subst bandIndex

def bandScalarBody : PTm 2 :=
  entry (entry (fstT (var 1)) (var 0)) (inst2 addressBody (var 0) (sndT (var 1)))

def bandScalar (p J c P T s : PTm n) :=
  ap2 (prodF bandScalarBody) s (pairT T (addressData p J c P))
ipra_subst bandScalar

theorem band_product_succ (p F S H T s : PTm n) :
    Γ ⊢[PRAAx] bandProduct p F S H T (succ s) ≐ liftMul p F S H (bandProduct p F S H T s) (entry T s) := by
  refine (product_fold_succ bandEntry _ _ _ _ s T).eqTrans (product_congr _ _ _ (.eqRefl _) ?_)
  ipra_eval [bandEntry,subst_entry]

theorem address_body (p J c P s : PTm n) :
    Γ ⊢[PRAAx] inst2 addressBody s (addressData p J c P) ≐ bandAddress p J c P s := by
  ipra_eval [addressBody,addressData,subst_bandAddress]

theorem band_index_succ (p J c P s : PTm n) :
    Γ ⊢[PRAAx] bandIndex p J c P (succ s) ≐ bandAddress p J c P s + bandIndex p J c P s :=
  (sum_succ' addressBody s _).eqTrans
    ((congrAdd (.eqRefl _) (address_body _ _ _ _ _)).eqTrans (add_comm _ _))

theorem band_scalar_succ (p J c P T s : PTm n) :
    Γ ⊢[PRAAx] bandScalar p J c P T (succ s) ≐
      entry (entry T s) (bandAddress p J c P s) * bandScalar p J c P T s := by
  refine (SumTactics.prod_succ' bandScalarBody s _).eqTrans ((congrMul (.eqRefl _) ?_).eqTrans (mul_comm _ _))
  ipra_eval [bandScalarBody,subst_entry,addressData,subst_bandAddress]

#print axioms band_product_succ
#print axioms address_body
#print axioms band_index_succ
#print axioms band_scalar_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
