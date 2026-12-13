import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsEulerRows

/-! The computed rational different is exactly the tail of the Euler polynomial after leading cancellation. Remainder uniqueness needs no restriction on the lengths of the two quotient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul horner hornerF evaluate horner_zero horner_succ
  canonical_congr horner_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open CyclotomicRowsProductDecomposition (remainderQuotient remainder_quotient_length
  remainder_decomposition)
open CyclotomicRowsEulerRows (differentRows eulerRows euler_rows_match different_input)
open CyclotomicRowsConstantBridge (monicList rowList sameEntries entries_at monic_list_length
  monic_list_lead row_list_length row_list_canonical value_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluate_tail (F E m z : PTm n) (hF : Γ ⊢[PRAAx] length F ≐ succ m)
    (lead : Γ ⊢[PRAAx] entry F zero ≐ qone) (hE : Γ ⊢[PRAAx] length E ≐ succ m) :
    Γ ⊢[PRAAx] evaluate E z ≐
      qadd (qmul (evaluate F z) (evaluate (singleton (entry E zero)) z)) (evaluate (tail F E m) z) := by
  have u := ((prefixes F E m z m).impE lead).impE (le_refl _)
  have q := (qmul_congr (congrAp3 hornerF hF (.eqRefl F) (.eqRefl z))
    (singleton_evaluation (entry E zero) z)).eqTrans (qmul_recode_right _ _)
  exact (congrAp3 hornerF hE (.eqRefl E) (.eqRefl z)).eqTrans (u.eqTrans
    (qadd_congr q.eqSymm (congrAp3 hornerF (tail_length F E m).eqSymm (.eqRefl (tail F E m)) (.eqRefl z))))

def euler (F f : PTm n) := eulerCoefficients (monicList F f) f

ipra_subst euler

theorem point (F f z : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (shape : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (monicList F f) z)
        (evaluate (remainderQuotient F (eulerRows F f) f f) z))
      (evaluate (rowList (differentRows F f) f) z) ≐
    qadd (qmul (evaluate (monicList F f) z) (evaluate (singleton (entry (euler F f) zero)) z))
      (evaluate (tail (monicList F f) (euler F f) f) z) :=
  (remainder_decomposition F _ f f z (different_input _ _ hf len shape)).eqSymm.eqTrans
    ((value_of_entries _ _ _ z (row_list_length _ _) (euler_length _ _)
      (euler_rows_match F f shape)).eqTrans
      (evaluate_tail _ _ f z (monic_list_length F f) (monic_list_lead _ _) (euler_length _ _)))

theorem different (F f : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (shape : Γ ⊢[PRAAx] rowShape F f zero) :
    Γ ⊢[PRAAx] sameEntries (rowList (differentRows F f) f)
      (tail (monicList F f) (euler F f) f) f := by
  refine remainder_coefficients_unique_lengths (monicList F f)
    (remainderQuotient F (eulerRows F f) f f) (singleton (entry (euler F f) zero))
    _ _ f f zero (monic_list_length _ _) (monic_list_lead _ _)
    (remainder_quotient_length _ _ _ _) (singleton_length _) (row_list_length _ _)
    (tail_length _ _ _) (row_list_canonical _ _) (tail_canonical _ _ _) ?_
  unfold sameDecomposition
  ipra_enter with [hf,len,shape]
  exact point _ _ _ hf len shape

#print axioms evaluate_tail
#print axioms point
#print axioms different

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction
