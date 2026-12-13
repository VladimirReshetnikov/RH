import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! Read the result of multiplying a polynomial value by any fixed vector. -/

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
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral filling_prefix_integral)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mulParams (p F S H X b N P d A : PTm n) := pairT (data p F S H X b N P d) A
ipra_subst mulParams

def mulWeight : PTm 2 := inst2 weight (var 0) (fstT (var 1))

def mulVector : PTm 2 :=
  let w := fstT (var 1)
  let a := fstT (fstT (fstT w))
  liftMul (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (sndT (var 1)) (inst2 vector (var 0) w)

theorem mul_weight (p F S H X b N P d A j : PTm n) : Γ ⊢[PRAAx]
    inst2 mulWeight j (mulParams p F S H X b N P d A) ≐ inst2 weight j (data p F S H X b N P d) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, pairT (data p F S H X b N P d) A] mulWeight ≐ _
  simp only [mulWeight,subst_inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 _ (.eqRefl _) (fst_pair _ _)

theorem mul_vector (p F S H X b N P d A j : PTm n) : Γ ⊢[PRAAx]
    inst2 mulVector j (mulParams p F S H X b N P d A) ≐
      liftMul p F S H A (inst2 vector j (data p F S H X b N P d)) := by
  ipra_eval [mulVector,mulParams,data,point,params,subst_liftMul,subst_inst2]
  exact product_congr _ _ _ (.eqRefl _) (vector_at p F S H X b N P d j).eqSymm

theorem mul_value (p F S H X b N P d A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) : Γ ⊢[PRAAx]
    liftMul p F S H A (value p F S H X b N P d) ≐
      weightedVector mulWeight mulVector (pw p (succ H)) F (succ d) (mulParams p F S H X b N P d A) := by
  refine lift_weighted weight vector mulWeight mulVector _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [_hi] using [subst_data,subst_mulParams]
  exact .andI (mul_weight _ _ _ _ _ _ _ _ _ _ _).eqSymm (mul_vector _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem mul_coord (p F S H X b N P d A j l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody mulWeight mulVector) j (pairT (mulParams p F S H X b N P d A) l) ≐
      integerLift (pw p (succ H)) (exponentCoefficient P d j) *
        entry (liftMul p F S H A (term p F S H X b N j)) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul ((mul_weight _ _ _ _ _ _ _ _ _ _ _).eqTrans (weight_at _ _ _ _ _ _ _ _ _ _))
      (entry_congr ((mul_vector _ _ _ _ _ _ _ _ _ _ _).eqTrans
        (product_congr _ _ _ (.eqRefl _) (vector_at _ _ _ _ _ _ _ _ _ _))) (.eqRefl _)))

#print axioms mul_weight
#print axioms mul_vector
#print axioms mul_value
#print axioms mul_coord

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
