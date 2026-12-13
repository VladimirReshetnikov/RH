import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstBound

/-! Commutation of evaluation with a variable power of a sparse list. -/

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

def start : PTm 1 :=
  let u := fstT (var 0)
  initial (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))

def powerStep : PTm 3 :=
  let u := fstT (var 2)
  product (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (var 1) (fstT (sndT (var 2)))

def power (p F S H P k : PTm n) :=
  ap2 (rec2 start powerStep) k (params p F S H P zero)
ipra_subst power [subst_params]

theorem power_zero (p F S H P : PTm n) :
    Γ ⊢[PRAAx] power p F S H P zero ≐ initial p F S H := by
  refine (rec2_zero start powerStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (params p F S H P zero) ≐ _
  ipra_eval [inst1,start,params,subst_initial]

theorem power_succ (p F S H P k : PTm n) :
    Γ ⊢[PRAAx] power p F S H P (succ k) ≐ product p F S H (power p F S H P k) P := by
  refine (rec2_succ start powerStep k _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 powerStep k (power p F S H P k) (params p F S H P zero) ≐ _
  ipra_eval [powerStep,params,subst_product]

theorem eval_power (p F S H P k z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] eval (pw p (succ H)) F (power p F S H P k) z ≐
      liftPower p F S H (eval (pw p (succ H)) F P z) k := by
  ipra_induct k using [subst_eval,subst_power,subst_liftPower]
  · ipra_rw [power_zero] using [subst_eval]
    exact (eval_initial _ _ _ _ _ hp).eqTrans
      (product_fold_zero (var 1) _ _ _ _ (eval (pw p (succ H)) F P z)).eqSymm
  · ipra_step [ih] with [hp,hF] using [subst_eval,subst_power,subst_liftPower,Fermat.subst_prime]
    ipra_scope i sh Δ shifting [p,F,S,H,P,z]
    ipra_rw [power_succ] using [subst_eval]
    have E := eval_product p' F' S' H' (power p' F' S' H' P' i) P' z' hp hF
    exact E.eqTrans ((product_congr _ _ _ ih (.eqRefl _)).eqTrans
      (product_fold_succ (var 1) _ _ _ _ i (eval (pw p' (succ H')) F' P' z')).eqSymm)

#print axioms power_zero
#print axioms power_succ
#print axioms eval_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
