import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMonomial

/-! Contract an integer polynomial against monomials with exponents read in radix b. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at weightedCoordinate)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def point (p F S H X b N : PTm n) := pairT (params p F S H X b) N
ipra_subst point

def term (p F S H X b N i : PTm n) := monomial p F S H X (degreeCounts b i N) N
ipra_subst term

def data (p F S H X b N P d : PTm n) := pairT (point p F S H X b N) (pairT P d)
ipra_subst data

def vector : PTm 2 :=
  let a := fstT (fstT (var 1))
  let m := fstT (fstT a)
  let r := sndT (fstT a)
  term (fstT m) (sndT m) (fstT r) (sndT r) (fstT (sndT a)) (sndT (sndT a))
    (sndT (fstT (var 1))) (var 0)

def weight : PTm 2 :=
  let a := fstT (fstT (var 1))
  let u := sndT (var 1)
  integerLift (pw (fstT (fstT (fstT a))) (succ (sndT (sndT (fstT a)))))
    (exponentCoefficient (fstT u) (sndT u) (var 0))

def value (p F S H X b N P d : PTm n) :=
  weightedVector weight vector (pw p (succ H)) F (succ d) (data p F S H X b N P d)
ipra_subst value

theorem vector_at (p F S H X b N P d j : PTm n) :
    Γ ⊢[PRAAx] inst2 vector j (data p F S H X b N P d) ≐ term p F S H X b N j := by
  ipra_eval [vector,data,point,params,subst_term]

theorem weight_at (p F S H X b N P d j : PTm n) :
    Γ ⊢[PRAAx] inst2 weight j (data p F S H X b N P d) ≐
      integerLift (pw p (succ H)) (exponentCoefficient P d j) := by
  ipra_eval [weight,data,point,params,subst_integerLift,subst_exponentCoefficient]

theorem coord (p F S H X b N P d j l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody weight vector) j (pairT (data p F S H X b N P d) l) ≐
      integerLift (pw p (succ H)) (exponentCoefficient P d j) * entry (term p F S H X b N j) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul (weight_at _ _ _ _ _ _ _ _ _ _) (entry_congr (vector_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms vector_at
#print axioms weight_at
#print axioms coord

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
