import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceActual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEstimate

/-! Evaluate a monomial in the lifted residue algebra by a product of powers. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (p F S H X A : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT X A)
ipra_subst params

def factor : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  liftPower (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (entry (fstT v) (var 0)) (entry (sndT v) (var 0))

def monomial (p F S H X A N : PTm n) :=
  liftedProduct factor p F S H N (params p F S H X A)
ipra_subst monomial [subst_params,subst_liftedProduct]

theorem factor_at (p F S H X A i : PTm n) : Γ ⊢[PRAAx]
    inst2 factor i (params p F S H X A) ≐
      liftPower p F S H (entry X i) (entry A i) := by
  ipra_eval [factor,params,subst_liftPower,subst_entry]

theorem monomial_zero (p F S H X A : PTm n) : Γ ⊢[PRAAx]
    monomial p F S H X A zero ≐ unit (liftPacket p F S H) :=
  product_fold_zero _ _ _ _ _ _

theorem monomial_succ (p F S H X A i : PTm n) : Γ ⊢[PRAAx]
    monomial p F S H X A (succ i) ≐
      liftMul p F S H (monomial p F S H X A i) (liftPower p F S H (entry X i) (entry A i)) :=
  (product_fold_succ factor _ _ _ _ i _).eqTrans
    (product_congr _ _ _ (.eqRefl _) (factor_at _ _ _ _ _ _ _))

#print axioms factor_at
#print axioms monomial_zero
#print axioms monomial_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
