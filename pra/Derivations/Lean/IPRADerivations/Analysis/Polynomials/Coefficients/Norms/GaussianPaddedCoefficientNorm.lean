import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding

/-! # One-norm of a padded list in ascending exponent order

The sum of the entry norms does not depend on the storage order.
The original coefficient list is descending, so after discarding the
zero tail the two parts are related by reversal. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianCoefficientL1

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalFiniteSumReversal (data subst_data reverseBody reverse_body_at)
open GaussianRationalL1 (qL1)
open GaussianRationalLinearProduct (qzero_norm)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open RationalArgmin (subst_rationalEq)
open RationalFiniteSum (term subst_term termwiseEq sum_ext)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalSumZero (zeroTail drop_tail)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P C H m e : PTm n}

def exponentBuffer (C m P H : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  entry (Syn.shift C) (var 0) ≐ exponentCoefficient (Syn.shift P) (Syn.shift H) (var 0))

ipra_subst exponentBuffer [subst_entry,subst_exponentCoefficient]

theorem exponentBuffer_at (h : Γ ⊢[PRAAx] exponentBuffer C m P H) (he : Γ ⊢[PRAAx] lt e m) :
    Γ ⊢[PRAAx] entry C e ≐ exponentCoefficient P H e := by
  ipra_elim h at e with [he] using [exponentBuffer,subst_entry,subst_exponentCoefficient]

private theorem norm_entry (C e : PTm n) :
    Γ ⊢[PRAAx] inst2 normBody e C ≐ qL1 (entry C e) := by
  change Γ ⊢[PRAAx] term normBody e C ≐ _
  rw [norm_body_at]
  exact .eqRefl _

private theorem buffer_tail (h : Γ ⊢[PRAAx] exponentBuffer C m P H) :
    Γ ⊢[PRAAx] zeroTail normBody (succ H) m C := by
  unfold zeroTail
  ipra_enter [he,ht] with [h] using [subst_exponentBuffer,subst_inst2,subst_scalarZero]
  have z := (exponentBuffer_at h he).eqTrans (exponent_outside _ _ _ ht)
  exact (norm_entry _ _).eqTrans ((qL1_congr z).eqTrans qzero_norm)

private theorem reverse_norm (P H e : PTm n) :
    Γ ⊢[PRAAx] term (reverseBody normBody) e (data (succ H) P) ≐ qL1 (entry P (monus H e)) :=
  (reverse_body_at normBody e (succ H) P).eqTrans
    ((congrInst2 normBody (succ_monus_succ H e) (.eqRefl P)).eqTrans (norm_entry _ _))

theorem exponentBuffer_norm (h : Γ ⊢[PRAAx] exponentBuffer C m P H)
    (hlen : Γ ⊢[PRAAx] length P ≐ succ H) (hm : Γ ⊢[PRAAx] le (succ H) m) :
    Γ ⊢[PRAAx] prefixNorm C m ≐ coefficientNorm P := by
  refine (drop_tail normBody (succ H) m C hm (buffer_tail h)).eqTrans ?_
  refine Prf.eqTrans ?_ (RationalSumSegments.sum_congr normBody hlen.eqSymm (.eqRefl P))
  refine Prf.eqTrans ?_ (RationalSumReversal.reverse normBody (succ H) P)
  refine sum_ext normBody (reverseBody normBody) (succ H) C (data (succ H) P) ?_
  unfold termwiseEq
  ipra_enter [he] with [h,hm] using [subst_exponentBuffer,subst_term,subst_rationalEq,subst_data]
  have read := (exponentBuffer_at h (le_trans he hm)).eqTrans
    (exponent_inside _ _ _ (Order.le_of_lt_succ he))
  exact RationalDivision.rationalEq_of_eq
    ((norm_entry _ _).eqTrans ((qL1_congr read).eqTrans (reverse_norm _ _ _).eqSymm))

#print axioms subst_exponentBuffer
#print axioms exponentBuffer_at
#print axioms exponentBuffer_norm

end LeanProofs.IPRA.Analysis.GaussianCoefficientL1
