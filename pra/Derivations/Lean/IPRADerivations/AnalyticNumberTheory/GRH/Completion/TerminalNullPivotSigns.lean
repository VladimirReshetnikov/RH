import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFamily

/-! Represent a signed numerator by its positive part plus q−1 times its negative part before reduction. The same modulus detects the scaled absolute numerator, without requiring normalized signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open SourceCoefficientReductionCertificate (pivotIdentity subst_pivotIdentity)
open SourceCoefficientReductionTriangularIdentity (pivotsBelow)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_sub' dvd_of_eq')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf)
open RationalPrimeValuation (nonzero)
open Valuation (val val_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
  (signedWeight subst_signedWeight weight_divisible signedCorrection signed_correction
   signed_difference extra_signed_difference signed_live signed_dvd_mul compose_signed_difference
   signed_sum_congruence)

def rowWeightBody : PTm 2 :=
  signedWeight (fstT (var 1)) (fstT (sndT (var 1)))
    (numeratorOf (entry (sndT (sndT (var 1))) (var 0)))

def rowWeights (p H u R N : PTm n) :=
  sequence rowWeightBody N (pairT (pw p (succ H)) (pairT (pw p u) R))
ipra_subst rowWeights

theorem row_weights_at (p H u R N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (rowWeights p H u R N) i ≐
      signedWeight (pw p (succ H)) (pw p u) (numeratorOf (entry R i)) := by
  refine (sequence_decode rowWeightBody hi).eqTrans ?_
  ipra_eval [rowWeightBody,subst_signedWeight,subst_numeratorOf,subst_entry]

theorem row_weights_live (p u R N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let H := val p (pw p u*zabs (numeratorOf (entry R i)))
    Γ ⊢[PRAAx] neg (rem (entry (rowWeights p H u R N) i) (pw p (succ H)) ≐ zero) := by
  intro H
  have hpos := le_trans Common.one_le_two hp.andE₁
  have pos := Common.one_le_mul _ _ (pw_one_le hpos u) h
  have ne := val_not_dvd hp.andE₁ (Common.pos_of_one_le pos)
  have a := row_weights_at p H u R N i hi
  exact .impI (ne.wk.impE (weight_divisible _ _ _ (pw_one_le hpos (succ H)).wk
    (dvd_congr a.wk Prf.hyp0)))

#print axioms row_weights_at
#print axioms row_weights_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
