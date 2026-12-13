import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstSparse

/-! Multiplication by a vector distributes over a sparse evaluation. -/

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

def mixed : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  liftMul (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT v) (vector (sndT v) (var 0))

def monomialWeight : PTm 2 := pw (sndT (var 1))
  (exponent (sndT (sndT (fstT (var 1)))) (var 0))
def mixedBody : PTm 2 := inst2 mixed (var 0) (fstT (var 1))

def mulData (p F S H V P z : PTm n) := pairT (params p F S H V P) z
ipra_subst mulData [subst_params]

theorem mixed_at (p F S H V P z i : PTm n) :
    Γ ⊢[PRAAx] inst2 mixedBody i (mulData p F S H V P z) ≐ liftMul p F S H V (vector P i) := by
  ipra_eval [mulData,params,mixedBody,mixed,subst_liftMul,subst_vector]

theorem weight_mul_at (p F S H V P z i : PTm n) :
    Γ ⊢[PRAAx] inst2 monomialWeight i (mulData p F S H V P z) ≐ pw z (exponent P i) := by
  ipra_eval [mulData,params,monomialWeight,subst_exponent]

theorem mul_eval (p F S H V P z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H V (eval (pw p (succ H)) F P z) ≐
      weightedVector monomialWeight mixedBody (pw p (succ H)) F (count P) (mulData p F S H V P z) := by
  refine lift_weighted weights vectors _ _ p F S H V _ (pairT P z) _ hp hF ?_
  ipra_enter [_hi] using [subst_mulData]
  refine .andI ((weight_at _ _ _).eqTrans (weight_mul_at _ _ _ _ _ _ _ _).eqSymm) ?_
  exact (product_congr _ _ _ (.eqRefl _) (vector_at _ _ _)).eqTrans
    (mixed_at _ _ _ _ _ _ _ _).eqSymm

#print axioms mixed_at
#print axioms weight_mul_at
#print axioms mul_eval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
