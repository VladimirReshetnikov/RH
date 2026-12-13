import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationConvColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationWidth

/-! Sum by columns to recover multiplication of the two lifted values on compatible supports. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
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

def fits (p F S H X b N P Q d k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶
    compatible (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H) (Syn.shift X)
      (Syn.shift b) (Syn.shift N) (Syn.shift P) (Syn.shift Q) (Syn.shift d) (Syn.shift k) (var 0))
ipra_subst fits [Syn.subst_shift,Syn.shift_subst]

theorem columns (p F S H X b N P Q d k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hl : Γ ⊢[PRAAx] lt l F) (h : Γ ⊢[PRAAx] fits p F S H X b N P Q d k) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (ap2 (sumF (pB convGrid)) (succ (d+k))
        (pairT (succ (d+k)) (convData p F S H X b N P Q d k l))) q ≐
      entry (liftMul p F S H (value p F S H X b N P d) (value p F S H X b N Q k)) l := by
  intro q
  refine (congrAp2 remF (trim _ _ (succ d) _ (Order.lt_succ_of_le (le_add_right d k)) ?_) (.eqRefl _)).eqTrans ?_
  · ipra_enter [hi] using [subst_convData]
    exact inactive_column _ _ _ _ _ _ _ _ _ _ _ _ _ hi
  · have v := (lift_comm p F S H (value p F S H X b N P d) (value p F S H X b N Q k) hp hF).eqTrans
      (mul_value p F S H X b N P d _ hp hF)
    refine Prf.eqTrans ?_ ((entry_congr v (.eqRefl l)).eqTrans (weighted_vector_at _ _ _ _ _ _ _ hl)).eqSymm
    refine rem_sum_congr _ _ _ _ _ (Common.pos_pw (Common.pos_of_two_le hp.andE₁) (succ H)) ?_
    dsimp only [q]
    ipra_enter [hi] with [hp,hF,hl] using [subst_convData,subst_mulParams,subst_prime,subst_value]
    exact column_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl (Common.le_of_lt_succ hi) (h.allOpen.wk.impE hi)

theorem product_at (p F S H X b N P Q d k l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F)
    (hP : Γ ⊢[PRAAx] prefixIntegral P d) (hQ : Γ ⊢[PRAAx] prefixIntegral Q k)
    (h : Γ ⊢[PRAAx] fits p F S H X b N P Q d k) :
    Γ ⊢[PRAAx] entry (value p F S H X b N (product P Q d k) (d+k)) l ≐
      entry (liftMul p F S H (value p F S H X b N P d) (value p F S H X b N Q k)) l :=
  (conv_rows _ _ _ _ _ _ _ _ _ _ _ _ hp hl hP hQ).eqTrans
    ((congrAp2 remF (fubini convGrid _ _ _) (.eqRefl _)).eqTrans (columns _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl h))

theorem product_value (p F S H X b N P Q d k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hP : Γ ⊢[PRAAx] prefixIntegral P d) (hQ : Γ ⊢[PRAAx] prefixIntegral Q k)
    (h : Γ ⊢[PRAAx] fits p F S H X b N P Q d k) :
    Γ ⊢[PRAAx] value p F S H X b N (product P Q d k) (d+k) ≐
      liftMul p F S H (value p F S H X b N P d) (value p F S H X b N Q k) := by
  refine value_eq p F S H X b N _ _ (HeckeColengthPackedMinor.width (liftPacket p F S H)) _
    ⟨_,_,rfl⟩ (lift_fields p F S H).andE₂ ?_
  ipra_enter [hl] with [hp,hF,hP,hQ,h] using [subst_prime,subst_fits,subst_value,subst_liftMul,
    subst_prefixIntegral,subst_product]
  exact product_at _ _ _ _ _ _ _ _ _ _ _ _ hp hF hl hP hQ h

#print axioms columns
#print axioms product_at
#print axioms product_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
