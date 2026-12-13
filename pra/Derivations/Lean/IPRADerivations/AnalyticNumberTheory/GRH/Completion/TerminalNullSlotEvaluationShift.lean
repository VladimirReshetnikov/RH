import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationSupport

/-! On occupied addresses the product of two evaluations has the expected shifted term. -/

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

def splits (p F S H X b N P Q d k i j : PTm n) :=
  neg (exponentCoefficient P d i ≐ qzero) ⟶ neg (exponentCoefficient Q k j ≐ qzero) ⟶
    term p F S H X b N (i+j) ≐ liftMul p F S H (term p F S H X b N i) (term p F S H X b N j)
ipra_subst splits

def compatible (p F S H X b N P Q d k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶
    splits (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift X)
      (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q) (Syn.shift d)
        (Syn.shift k) (Syn.shift i) (var 0))
ipra_subst compatible [Syn.subst_shift,Syn.shift_subst]

theorem supports (q A B Y Z l : PTm n)
    (h : Γ ⊢[PRAAx] neg (A ≐ qzero) ⟶ neg (B ≐ qzero) ⟶ Y ≐ Z) :
    Γ ⊢[PRAAx] integerLift q A * integerLift q B * entry Y l ≐
      integerLift q A * (integerLift q B * entry Z l) := by
  ipra_cases (eq_or_ne A qzero) as [ha,ha] with [h]
  · have z := zero_read q A ha
    exact (mul_eq_zero_of_left (mul_eq_zero_of_left z)).eqTrans (mul_eq_zero_of_left z).eqSymm
  ipra_cases (eq_or_ne B qzero) as [hb,hb] with [h,ha]
  · have z := zero_read q B hb
    exact (mul_eq_zero_of_left (mul_eq_zero_of_right z)).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left z)).eqSymm
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (entry_congr ((h.impE ha).impE hb) (.eqRefl _))))

theorem shifted (p F S H X b N P Q d k l i j : PTm n)
    (h : Γ ⊢[PRAAx] splits p F S H X b N P Q d k i j) :
    let A := term p F S H X b N i
    Γ ⊢[PRAAx] cell p F S H X b N P Q d k l (i+j) i ≐
      integerLift (pw p (succ H)) (exponentCoefficient P d i) *
        inst2 (coordinateBody mulWeight mulVector) j (pairT (mulParams p F S H X b N Q k A) l) := by
  intro A
  refine (inside _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_add_right _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (mul_coord _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)
  unfold liftConvolutionTerm
  ipra_rw [Common.monus_of_eq (Prf.eqRefl (Γ := Γ) (i+j))] using [subst_exponentCoefficient,subst_integerLift]
  exact supports _ _ _ _ _ _ h

#print axioms supports
#print axioms shifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
