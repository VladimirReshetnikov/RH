import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationScale

/-! The triangular convolution grid keeps exactly the terms whose first exponent fits the row. -/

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

def convData (p F S H X b N P Q d k l : PTm n) :=
  pairT (data p F S H X b N P d) (pairT (pairT Q k) l)
ipra_subst convData

def cell (p F S H X b N P Q d k l e i : PTm n) :=
  eqb (monus i e) zero * liftConvolutionTerm (pw p (succ H)) P Q d k e i *
    entry (term p F S H X b N e) l
ipra_subst cell

def convGrid : PTm 3 :=
  let z := fstT (var 2)
  let y := sndT (var 2)
  let g := fstT (fstT z)
  let a := fstT (fstT g)
  let r := sndT (fstT g)
  let w := sndT g
  let u := sndT z
  let v := fstT y
  cell (fstT a) (sndT a) (fstT r) (sndT r) (fstT w) (sndT w) (sndT (fstT z)) (fstT u)
    (fstT v) (sndT u) (sndT v) (sndT y) (var 0) (var 1)

theorem conv_cell (p F S H X b N P Q d k l e i : PTm n) :
    Γ ⊢[PRAAx] inst3 convGrid e i (convData p F S H X b N P Q d k l) ≐
      cell p F S H X b N P Q d k l e i := by
  ipra_eval [convGrid,convData,data,point,params,subst_cell]

theorem low (p F S H X b N P Q d k l e i : PTm n)
    (h : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] cell p F S H X b N P Q d k l e i ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (eqb_of_ne
    (Order.ne_symm (Common.ne_of_lt (Common.one_le_monus_of_lt _ _ h)))))

theorem inside (p F S H X b N P Q d k l e i : PTm n)
    (h : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] cell p F S H X b N P Q d k l e i ≐
      liftConvolutionTerm (pw p (succ H)) P Q d k e i * entry (term p F S H X b N e) l :=
  congrMul ((congrMul (eqb_of_eq h) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)

#print axioms conv_cell
#print axioms low
#print axioms inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
