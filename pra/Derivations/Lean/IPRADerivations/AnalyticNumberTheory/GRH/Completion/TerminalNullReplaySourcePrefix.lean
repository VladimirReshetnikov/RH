import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftPairing

/-! Unfold the lifted dot product by source coordinate. Each step adds
one vector product and keeps the full modulus of the packet. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open MinorSubst (address subst_address)
open HeckeColengthResidueMatrixProductFold (matrixCellSum subst_matrixCellSum)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector sum_congr)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueVectorSumFold (residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthCarryCoefficientSum (dot_vector_body_at)
open TerminalRowMultiplicity (subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def partialDot (p F S H Y x N m s b k t : PTm n) :=
  matrixCellSum (liftPacket p F S H) (liftTensor p F H) Y (vector x N m s b) t k zero
ipra_subst partialDot

theorem dot_zero (p F S H Y x N m s b k : PTm n) :
    Γ ⊢[PRAAx] partialDot p F S H Y x N m s b k zero ≐ liftZero p F H := by
  have fields := lift_fields (Γ := Γ) p F S H
  refine (residue_vector_sum_fold_zero _ _ _ _).eqTrans ?_
  ipra_rw [fields.andE₁,fields.andE₂] using [subst_digitRows]

theorem dot_next (p F S H Y x N m s b k a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) :
    let P := liftPacket p F S H
    Γ ⊢[PRAAx] partialDot p F S H Y x N m s b k (succ a) ≐
      sumVector (modulus P) (width P) (partialDot p F S H Y x N m s b k a)
        (liftMul p F S H (cell Y k a) (entry x (address N m s b a))) := by
  intro P
  refine (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact (dot_vector_body_at _ _ _ _ _ _ _ _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (vector_at _ _ _ _ _ _ ha))

#print axioms dot_zero
#print axioms dot_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
